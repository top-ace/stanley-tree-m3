module
public import StanleyM3.Gamma.Singular

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {ι : Type} {T' : Finset ι} {f : ι → R}

theorem finite_peak (h : ∀ i ∈ T', (wt (f i)).natDegree ≤ k) :
    (wt (∏ i ∈ T', f i)).natDegree ≤ T'.card*k ∧
    layer (∏ i ∈ T', f i) (T'.card*k) = ∏ i ∈ T', layer (f i) k := by
  classical
  induction T' using Finset.induction_on with
  | empty => simp [layer]
  | @insert i T hi ih =>
    obtain ⟨hd,he⟩ := ih fun j hj => h _ (by simp [hj])
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm,
      layer_peak (h i (by simp)) hd,he,map_mul]
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add (h i (by simp)) hd),rfl⟩

def tip (k : ℕ) (t z : RTree) := dropTo k 0 z+label k t

theorem degree_label (k : ℕ) (z : RTree) : (wt (label k z)).natDegree ≤ k := by
  rw [label,layer_pure];exact natDegree_C_mul_X_pow_le ..

theorem degree_tip (k : ℕ) (t z : RTree) : (wt (tip k t z)).natDegree ≤ k := by
  rw [tip,dropTo,show scalar 0=0 from map_zero _,zero_mul,add_zero,map_add,map_neg]
  exact natDegree_add_le_of_degree_le (by rw [natDegree_neg]; exact initial_degree _ le_rfl) (degree_label ..)

theorem tip_peak (k : ℕ) (t z : RTree) : layer (tip k t z) k = label k t-label k z := by
  rw [tip,Connected.layer_add,drop_layer,layer_pure_eq (show Pure k (label k t) from layer_pure ..),
    ite_eq_left (by omega),show scalar 0=0 from map_zero _,zero_mul];ring

theorem peak_one (k q : ℕ) (t : RTree) (x : Fin m → RTree) (i : Fin m) :
    layer (label q (x i)*(∏ j ∈ univ.erase i, tip k t (x j))) (q+(m-1)*k) =
      label q (x i)*(∏ j ∈ univ.erase i, (label k t-label k (x j))) := by
  obtain ⟨hd,he⟩ := finite_peak (T':=univ.erase i) (f:=fun j => tip k t (x j))
    (fun _ _ => degree_tip ..)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at hd he
  rw [layer_peak (degree_label ..) hd,layer_pure_eq (show Pure q (label q (x i)) from layer_pure ..),he]
  simp only [tip_peak]

namespace Frame
variable (p : Frame g x y q w)
include p

theorem no_coordinate (H : Access g q 0 w) (ht : Supports a q 0 (l+h) (label q)) : False := by
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  have hz : layer (markOne l h (tip k (x i)) (label q)) (q+(m-1)*k) = 0 :=
    by rw [p.order];exact p.test_one H ht i
  rw [markOne_sum p.toMatching,layer_sum] at hz
  simp only [Path.layer_sub,peak_one] at hz
  simp only [p.same,← sub_mul] at hz
  rw [sum_eq_single_of_mem i (mem_univ _)] at hz
  · have hn : label q (x i) ≠ label q (y i) := by
      intro e
      have hh := (p.diagP i).2
      rw [Path.layer_sub] at hh
      exact hh (sub_eq_zero.mpr e.symm)
    exact mul_ne_zero (sub_ne_zero.mpr hn)
      (prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr
        (p.unique.ne (mem_erase.mp hj).1.symm)) hz
  intro j _ hj
  rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩) (sub_self _),mul_zero]

/-- The entire upper path cannot still be common at the diagonal
difference. This deals directly with the boundary where the first
directional discrepancy has weight q itself. -/
theorem no_common (hh : 2*q < a) (hu : Path.CommonUpper (l+h) q) : False := by
  have H := p.full_cost hu hh
  exact p.no_coordinate H (H.stage.coordinate le_rfl (.inr rfl) hu)

end Frame

end StanleyM3.Gamma
