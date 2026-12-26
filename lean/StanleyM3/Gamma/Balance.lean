module
public import StanleyM3.Gamma.Response

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f : RTree → R}

theorem finite_weight {ι : Type} {T : Finset ι} {F A : ι → R}
    (h : ∀ i ∈ T, WeightAt (F i) k (A i)) :
    WeightAt (∏ i ∈ T, F i) (T.card*k) (∏ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [prod_empty,card_empty,zero_mul];simpa [layer] using WeightAt.start 1
  | @insert i T hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (h i (by simp)).mul (ih fun j hj => h _ (by simp [hj]))

theorem product_root (g : Data a m s k l h u) (hs : Stage a m s k L e l h u)
    (hc : CostLow (price a L e) w (bigDelta l h)) (hf : Supports a L e (l+h) f)
    {z : RTree} (hz : z ∈ l) (h₁ : Agree k (shifted f z) 0) :
    response l h f w = -layer (product (fun t => shifted f t-shifted f z) h) w := by
  have hp := response_shift g hs hc hf (A:=0) (B:= -shifted f z) (by
    rw [layers_agree (h₁.vanish_neg) g.positive];simp [layer])
  have he : product (fun t => shifted f t-shifted f z) l = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨z,hz,sub_self _⟩)
  simp only [add_zero,← sub_eq_add_neg,he,zero_sub,layer,map_neg,coeff_neg] at hp
  exact hp

def discr (x : Fin m → RTree) (k : ℕ) (i : Fin m) :=
  ∏ t ∈ univ.erase i, (label k (x t)-label k (x i))

theorem discr_ne (p : Matching g x y) (i : Fin m) : discr x k i ≠ 0 :=
  prod_ne_zero_iff.mpr fun _j hj => sub_ne_zero.mpr (p.unique.ne (mem_erase.mp hj).1)

namespace Frame
variable (p : Frame g x y q w)
include p

theorem evaluate (hs : Stage a m s k L e l h u)
    (hc : CostLow (price a L e) w (bigDelta l h)) (hf : Supports a L e (l+h) f)
    (hl : ∀ z ∈ l+h, WeightAt (shifted f z) k (A * label k z))
    (i : Fin m) (hh : Agree q (shifted f (y i)-shifted f (x i)) 0) :
    response l h f w = - (layer (shifted f (y i)-shifted f (x i)) q *
      (A^(m-1) * discr x k i)) := by
  rw [product_root g hs hc hf (p.memL i) (hl _ (p.inL i)).low,product,list_prod p.right,
    ← mul_prod_erase _ _ (mem_univ i)]
  have ho (j : Fin m) (_ : j ∈ univ.erase i) :
      WeightAt (shifted f (y j)-shifted f (x i)) k (A*(label k (x j)-label k (x i))) := by
    rw [mul_sub,← p.same j]
    exact (hl _ (p.inR j)).sub (hl _ (p.inL i))
  have he := (WeightAt.mk hh rfl).mul (finite_weight ho)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,p.order,prod_mul_distrib,
    prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at he
  exact congrArg Neg.neg he.value

theorem standard (z : ℚ) : Same x y (baseSlope k z) :=
  fun i => by rw [baseSlope,baseSlope,p.same,initial_common g.toGamma (p.inR i) (p.inL i)]

theorem standard_lead (z : ℚ) (i : Fin m) :
    response l h (baseSlope k z) w =
      - (layer ((y i).Q-(x i).Q) q * ((1+scalar z)^(m-1)*discr x k i)) := by
  have he : shifted (baseSlope k z) (y i)-shifted (baseSlope k z) (x i) =
      (y i).Q-(x i).Q := by
    rw [shifted,shifted,p.standard z i,add_sub_add_right_eq_sub]
  rw [p.evaluate g.basic p.base_cost (g.base_support z)
    (fun t ht => base_lead (by rw [g.maximal _ ht]; have := g.short; omega) z) i
    (by rw [he];exact (p.diagQ i).1),he]

end Frame

end StanleyM3.Gamma
