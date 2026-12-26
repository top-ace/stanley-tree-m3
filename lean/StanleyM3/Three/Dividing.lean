module
public import StanleyM3.Three.Budgets

/-! Extract an actual power of the cost-one variable from a vanishing
cost interval. This removes lower powers before evaluating the root. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {w z : ℕ} {S : Finset ℕ}

theorem indicator_coeff (r : ℕ) (F : R) (i : ℕ) :
    p r ^ i ∣ (cost (Disjoint.indicator r) F).coeff i := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C t =>
    have h : cost (Disjoint.indicator r) (MvPolynomial.C t) = C (MvPolynomial.C t) := by
      simp [cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
    rw [h,coeff_C]
    split
    · next hi => rw [hi,pow_zero];exact one_dvd _
    exact dvd_zero _
  | add _ _ h₁ h₂ => rw [map_add,coeff_add];exact dvd_add (h₁ i) (h₂ i)
  | mul_X F j ih =>
    rw [cost_mul_p]
    by_cases hj : j = r
    · subst j
      rw [Disjoint.indicator,ite_eq_left rfl]
      split
      · next h =>
        conv_lhs => rw [← Nat.sub_add_cancel h,pow_succ]
        exact mul_dvd_mul (ih _) (dvd_refl _)
      exact dvd_zero _
    rw [Disjoint.indicator,ite_eq_right hj,ite_eq_left (Nat.zero_le _),Nat.sub_zero]
    exact dvd_mul_of_dvd_left (ih _) _

theorem factor_high (he : High (Disjoint.indicator r) n F) : p r ^ n ∣ F := by
  rw [← Pairing.cost_eval (Disjoint.indicator r) F,eval_eq_sum_range]
  apply dvd_sum
  intro i _
  by_cases hi : i < n
  · rw [X_pow_dvd_iff.mp he i hi,zero_mul];exact dvd_zero _
  exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (not_lt.mp hi)).trans (indicator_coeff _ _ i)) _

theorem high_power (r n : ℕ) (F : R) : High (Disjoint.indicator r) n (p r ^ n * F) := by
  rw [High,map_mul,map_pow,cost_p,Disjoint.indicator,ite_eq_left rfl,pow_one,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

theorem pd_extra (hi : i ≠ r) (n : ℕ) (F : R) :
    pderiv i (p r^n*F) = p r^n * pderiv i F := by
  rw [pderiv_mul,MvPolynomial.pderiv_pow,show pderiv i (p r) = 0 from
    pderiv_X_of_ne hi.symm,mul_zero,zero_mul,zero_add]

theorem full_extraction (hS : ∀ i ∈ S, 1 < i) (hr : r ∈ S)
    (he : (free S F).coeff w = p r ^ n * G) :
    slice w (pd r n F) = (n.factorial:ℚ[X]) * clearMarks G := by
  rw [slice,← clear_coeff hS,← free_pd_iter hr (hS _ hr),he,clear_pd (hS _ hr)]

theorem marked_extraction (hS : ∀ i ∈ S, 1 < i) (hr : r ∈ S)
    (he : (free S F).coeff w = p r ^ n * G)
    (hi : i ∈ S) (hne : i ≠ r) :
    slice w (pderiv i (pd r n F)) = (n.factorial:ℚ[X]) * clearMarks (pderiv i G) := by
  rw [pd_comm]
  exact full_extraction hS hr (by rw [← free_pd hi (hS _ hi),he,pd_extra hne])

theorem lower_extraction (hS : ∀ i ∈ S, 1 < i) (hr : r ∈ S)
    (he : (free S F).coeff w = p r ^ n * G) (hn : 0 < n) :
    slice w (pd r (n-1) F) = 0 := by
  rw [slice,← clear_coeff hS,← free_pd_iter hr (hS _ hr),he]
  convert clear_lower (hS _ hr) G (n-1) using 1
  rw [Nat.sub_add_cancel hn]

end StanleyM3.Three

