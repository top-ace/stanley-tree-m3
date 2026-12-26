module
public import StanleyM3.Cross.JetColumns

/-! The polarized second product is a bilinear expression in the paired differences and sums. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {S : Finset (Fin m)} {U T E X Y : Fin m → R}

theorem sum_distinct_swap (S : Finset (Fin m)) (F : Fin m → Fin m → R) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,F i j) = ∑ i ∈ S, ∑ j ∈ S.erase i,F j i := by
  have he (i : Fin m) : S.erase i=S.filter (fun j => j ≠ i) := by
    ext j
    simp [and_comm]
  simp only [he,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases h : i=j
    · rw [h]
    simp [h,Ne.symm h]

def polar (S : Finset (Fin m)) (E U T : Fin m → R) :=
  ∑ i ∈ S,∑ j ∈ S.erase i,U i*T j*∏ t ∈ (S.erase i).erase j,E t

theorem polar_symm (S : Finset (Fin m)) (E U T : Fin m → R) :
    polar S E U T = polar S E T U := by
  rw [polar,polar,sum_distinct_swap]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (U _),erase_right_comm]

theorem polar_sub (S : Finset (Fin m)) (E X Y : Fin m → R) :
    norm2 S E X - norm2 S E Y = polar S E (X-Y) (X+Y) := by
  have he : polar S E (X-Y) (X+Y) =
      norm2 S E X + polar S E X Y - polar S E Y X - norm2 S E Y := by
    simp only [norm2,polar,Pi.sub_apply,Pi.add_apply,sub_mul,mul_add,add_mul,
      sum_add_distrib,sum_sub_distrib]
    ring
  rw [he,polar_symm S E X Y,add_sub_cancel_right]

theorem uniform_product (h : ∀ i,Agree H (E i) 0) (S : Finset (Fin m)) :
    Agree (S.card*H) (∏ i ∈ S,E i) 0 := by
  induction S using Finset.induction_on with
  | empty => intro i hi;simp at hi
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (h i).vanish_mul ih

theorem polar_compare (he : ∀ i, Agree H (E i) 0) (hu : ∀ i, Agree j (U i) 0)
    (ht : ∀ i, Agree d (A*T i) (B*E i)) (S : Finset (Fin m)) :
    Agree (d+(j+(S.card-2)*H)) (A*polar S E U T) (B*(S.card-1:ℕ)*norm1 S E U) := by
  rw [polar,norm1,mul_sum,mul_sum]
  apply agree_sum
  intro i hi
  rw [mul_sum]
  have hv : B*(S.card-1:ℕ)*(U i * ∏ t ∈ S.erase i,E t) =
      ∑ _j ∈ S.erase i,B*(U i * ∏ t ∈ S.erase i,E t) := by
    rw [sum_const,card_erase_of_mem hi,nsmul_eq_mul]
    ring
  rw [hv]
  apply agree_sum
  intro v hv
  have hp := uniform_product he ((S.erase i).erase v)
  rw [card_erase_of_mem hv,card_erase_of_mem hi,show S.card-1-1=S.card-2 by omega] at hp
  have hh := trans_product (ht v) ((hu i).vanish_mul hp)
  rw [← prod_erase_mul _ _ hv]
  convert hh using 1 <;> ring

end StanleyM3.Cross
