module
public import StanleyM3.Shared.Segment

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
open Polynomial.Bivariate
variable {K : Type} [Field K] {A' : RTree → K[X]} {P : K[X]}

theorem ord_at_least (hp : P ≠ 0) : X^n ∣ P ↔ n ≤ P.natTrailingDegree := by
  rw [X_pow_dvd_iff]
  exact ⟨fun h => le_of_not_gt fun e => (trailingCoeff_ne_zero.mpr hp) (h _ e),
    fun h _ hi => coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le h)⟩

theorem product_order (hn : ∀ x ∈ l, ¬ X^d ∣ A' x) :
    (l.map A').prod ≠ 0 ∧ (l.map A').prod.natTrailingDegree ≤ l.card*(d-1) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun y hy => hn _ (by simp [hy]))
    have hx := hn x (by simp)
    have hz : A' x ≠ 0 := fun h => hx (by rw [h];exact dvd_zero _)
    rw [ord_at_least hz] at hx
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,Nat.succ_mul,
      natTrailingDegree_mul hz h₁]
    exact ⟨mul_ne_zero hz h₁,by omega⟩

theorem sum_shift (A : RTree → K[X]) (l : Multiset RTree) :
    (l.map fun x => A x-1).sum = (l.map A).sum - l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,Multiset.sum_cons,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem first_pole (A : RTree → K[X]) (he : l.card=h.card) (hp : 0 < l.card) (n : ℕ) :
    ((bundle A l-bundle A h).coeff n).coeff (l.card-1) =
      ((l.map A).sum-(h.map A).sum).coeff n := by
  rw [bundle_lin,bundle_lin,coeff_sub,coeff_sub,swap_entry,swap_entry,
    lin_second _ hp,he,lin_second _ (hp.trans_eq he),sum_shift,sum_shift,he,
    ← coeff_sub,sub_sub_sub_cancel_right]

variable [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

namespace Initial
variable (w : Initial g φ z n j)
include w

theorem limit (sg : Segment g d) {b : K} (hb : b ∈ g.colors φ) :
    n ≤ g.count φ b*(a-d-1) := by
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (g.count_pos φ hb)
  have hh (y) (hy : y ∈ g.partR φ b) := sg.distance w.toCollision
    (x:=x) (group_mem.mp hx).1 (y:=y) (group_mem.mp hy).1
  obtain ⟨hn,he⟩ := product_order hh
  have hd := bundle_test (atom φ) hx (w.low b hb)
  rw [ord_at_least hn] at hd
  rw [← g.size_eq] at he
  exact hd.trans he

theorem no_simple_poles (sg : Segment g d) (hv : a-d ≤ n) {b : K} (hb : b ∈ g.colors φ) :
    g.pole φ n 1 b = 0 := by
  have hp := g.count_pos φ hb
  have hd : X^(a-d) ∣ ((g.partL φ b).map (atom φ)).sum - ((g.partR φ b).map (atom φ)).sum := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [← first_pole _ (g.size_eq φ b) hp]
    have e := X_pow_dvd_iff.mp (w.low b hb) i (hi.trans_le hv)
    rw [Data.change] at e
    rw [e,coeff_zero]
  have he := sg.equality
    (fun _ h => Multiset.mem_add.mpr (.inl (group_mem.mp h).1))
    (fun _ h => Multiset.mem_add.mpr (.inr (group_mem.mp h).1)) hd
  change ((g.partL φ b).map (atom φ)).sum = ((g.partR φ b).map (atom φ)).sum at he
  rw [Data.pole,ite_eq_left (show 1 ≤ g.count φ b from hp),Data.row,Data.change,Data.count,first_pole _ (g.size_eq φ b) hp,
    he,sub_self,coeff_zero]

end Initial

end StanleyM3.Shared
