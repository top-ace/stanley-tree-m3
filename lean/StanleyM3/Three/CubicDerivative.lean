module
public import StanleyM3.Three.MatchedRow

/-! Extract the cubic layer from the full marked polynomial. A
repeated current mark gives an additional factor three. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_mul pderiv_comm pderiv_X_self pderiv_X_of_ne)
open Finset
variable {g : ℕ → ℚ[X]} {w : ℕ} {H : R}

theorem linear_zero (ha : 2*b<a) (hb : 0<b) (n : ℕ) (g : ℕ → ℚ[X]) :
    clearMarks (linearMarks a b n g) = 0 := by
  rw [linearMarks,map_sum]
  apply sum_eq_zero
  intro i hi
  rw [map_mul,clear_high ((earlier_window ..).above ha hb _ hi),zero_mul]

theorem linear_derivative (ha : 2*b<a) (hb : 0<b) (hi : i ∈ window a b)
    (n : ℕ) (g : ℕ → ℚ[X]) (H : R) :
    clearMarks (pderiv i (linearMarks a b n g * H)) = g (a-i) * clearMarks H := by
  rw [pderiv_mul,map_add,map_mul,map_mul,linear_zero ha hb,zero_mul,add_zero,
    linearMarks,map_sum,map_sum]
  congr 1
  rw [sum_eq_single_of_mem i hi]
  · rw [pderiv_mul,show pderiv i (p i) = 1 from pderiv_X_self i,one_mul,map_add,map_mul,
      clear_high ((earlier_window ..).above ha hb _ hi),zero_mul,add_zero,clear_stamp]
  intro j hj hne
  rw [pderiv_mul,show pderiv i (p j) = 0 from pderiv_X_of_ne hne,zero_mul,zero_add,
    map_mul,clear_high ((earlier_window ..).above ha hb _ hj),zero_mul]

theorem clear_next (hi : 1 < i) (F : R) (n : ℕ) :
    clearMarks (pd i (n+1) (p i^n * F)) =
      ((n+1).factorial : ℚ[X]) * clearMarks (pderiv i F) := by
  induction n with
  | zero => simp only [pow_zero,one_mul,pd_succ,pd_zero];norm_num
  | succ n ih =>
    rw [show p i^(n+1) * F = p i * (p i^n*F) by ring,
      pd_affine MvPolynomial.pderiv_one (show pderiv i (p i)=1 from pderiv_X_self i),
      map_add,map_mul,clear_high hi,zero_mul,zero_add,map_nsmul,Nat.add_sub_cancel,
      one_mul,ih,nsmul_eq_mul,Nat.factorial_succ (n+1),Nat.cast_mul,mul_assoc]

theorem cubic_clear (hi : 1 < i) (j : ℕ) (F : R) :
    clearMarks (pderiv j (pd i 2 (p i^2 * F))) =
      (if j = i then 6 else 2) * clearMarks (pderiv j F) := by
  by_cases h : j = i
  · subst j
    rw [← pd_succ,clear_next hi,ite_eq_left rfl]
    norm_num [Nat.factorial]
  have hd : pderiv j (p i ^ 2) = 0 := by
    rw [MvPolynomial.pderiv_pow,show pderiv j (p i) = 0 from pderiv_X_of_ne (Ne.symm h),mul_zero]
  rw [pd_comm,pderiv_mul,hd,zero_mul,zero_add,clear_pd hi,ite_eq_right h]
  norm_num [Nat.factorial]

theorem fewer (hi : 1 < i) (hj : j ≠ i) (hk : k ≠ i) (F : R) :
    clearMarks (pderiv j (pderiv k (pderiv i (p i^2*F)))) = 0 := by
  have hd (t) (ht : t ≠ i) (G : R) : pderiv t (p i^2 * G) = p i^2 * pderiv t G := by
    rw [pderiv_mul,MvPolynomial.pderiv_pow,show pderiv t (p i)=0 from pderiv_X_of_ne ht.symm,
      mul_zero,zero_mul,zero_add]
  rw [pderiv_comm k i,pderiv_comm j i,hd k hk,hd j hj]
  exact clear_lower hi _ 1

end StanleyM3.Three

