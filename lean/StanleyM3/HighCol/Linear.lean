module
public import StanleyM3.HighCol.Near

/-! Monic linear forms in one distinguished label. Partial derivatives
give the coordinate without choosing an order on the other variables. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self)
variable {d i j r n a h : ℕ} {F G H L : R} {x y : RTree}

theorem subst_self (r : ℕ) (F : R) : subst r (p r) F = F := by
  have h : subst r (p r) = AlgHom.id ℚ R := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = r
    · subst i
      exact subst_at .. 
    exact subst_ne _ hi
  rw [h]
  rfl

theorem mark_injective (r : ℕ) : Function.Injective (mark r) := by
  intro f g h
  have e := congrArg (eval (p r)) h
  rwa [mark_eval, mark_eval, subst_self, subst_self] at e

theorem fixed (h : pderiv r F = 0) (G : R) : subst r G F = F := by
  have hd : derivative (mark r F) = 0 := by rw [← mark_deriv, h, map_zero]
  have hg : subst r G F = subst r (p r) F := by
    rw [← mark_eval, ← mark_eval, eq_C_of_derivative_eq_zero hd, eval_C, eval_C]
  exact hg.trans (subst_self ..)

theorem shift_one (h : pderiv r F = 0) {G : R} (he : F+G = 0) :
    (subst r (p r + G)).comp (subst r (p r + F)) = AlgHom.id ℚ R := by
  apply MvPolynomial.algHom_ext
  intro i
  change subst r _ (subst r _ (p i)) = p i
  by_cases hi : i = r
  · subst i
    rw [subst_at, map_add, subst_at, fixed h, add_assoc, add_comm G F, he, add_zero]
  rw [subst_ne _ hi, subst_ne _ hi]

theorem linear_prime (h : pderiv r L = 1) : Prime L := by
  let F := L-p r
  have hf : pderiv r F = 0 := by rw [show F = L-p r from rfl, map_sub, h, p, pderiv_X_self, sub_self]
  have hg : pderiv r (-F) = 0 := by rw [map_neg, hf, neg_zero]
  let e := AlgEquiv.ofAlgHom _ _ (shift_one hg (neg_add_cancel _)) (shift_one hf (add_neg_cancel _))
  have he : e (p r) = L := by
    change subst r (p r + F) (p r) = L
    rw [subst_at, show F = L-p r from rfl, add_sub_cancel]
  rw [← he, MulEquiv.prime_iff e]
  exact MvPolynomial.prime_X

theorem linear_factor (hL : pderiv r L = 1) (hF : pderiv r (pderiv r F) = 0) (hd : L ∣ F) :
    F = L * pderiv r F := by
  by_cases hz : F = 0
  · rw [hz, map_zero, mul_zero]
  have hd2 : derivative (derivative (mark r F)) = 0 := by
    rw [← mark_deriv, ← mark_deriv, hF, map_zero]
  rw [derivative_eq_zero, natDegree_derivative] at hd2
  have hp : (mark r L).natDegree ≠ 0 := derivative_ne_zero.mp (by
    rw [← mark_deriv, hL, map_one]; exact one_ne_zero)
  obtain ⟨G, rfl⟩ := hd
  have hm : mark r L * mark r G ≠ 0 := by
    rw [← map_mul]
    exact (map_ne_zero_iff _ (mark_injective r)).mpr hz
  rw [map_mul, natDegree_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)] at hd2
  have hg : pderiv r G = 0 := by
    apply mark_injective r
    rw [mark_deriv, map_zero, derivative_eq_zero]
    omega
  rw [pderiv_mul, hL, hg, mul_zero, add_zero, one_mul]

theorem linear_unique (hL : pderiv r L = 1) (hF : pderiv r F = 1) (hd : L ∣ F) :
    F = L := by
  simpa only [hF, mul_one] using linear_factor hL (F := F) (by rw [hF, MvPolynomial.pderiv_one]) hd

end StanleyM3.HighCol
