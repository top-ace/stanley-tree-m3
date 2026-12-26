module
public import StanleyM3.Disjoint.Polarize

/-! Exact expansion along any finite list of increment variables.
Mixed second derivatives may agree only after the baseline specialization
provided that all third derivatives already vanish. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {K : Type} [CommRing K] [Algebra ℚ K]
variable {F G : R} {S : Finset ℕ} {T : R →ₐ[ℚ] K} {D : ℕ → K}

def ray (T : R →ₐ[ℚ] K) (D : ℕ → K) : R →ₐ[ℚ] K[X] :=
  MvPolynomial.aeval fun i => C (T (p i)) + X*C (D i)

def moved (T : R →ₐ[ℚ] K) (D : ℕ → K) : R →ₐ[ℚ] K :=
  MvPolynomial.aeval fun i => T (p i)+D i

theorem ray_p (T : R →ₐ[ℚ] K) (D : ℕ → K) (i : ℕ) :
    ray T D (p i) = C (T (p i)) + X*C (D i) := MvPolynomial.aeval_X ..

theorem moved_p (T : R →ₐ[ℚ] K) (D : ℕ → K) (i : ℕ) :
    moved T D (p i) = T (p i)+D i := MvPolynomial.aeval_X ..

theorem ray_zero (T : R →ₐ[ℚ] K) (D : ℕ → K) (F : R) :
    (ray T D F).eval 0 = T F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [ray,MvPolynomial.aeval_C,Polynomial.algebraMap_apply,eval_C]
    exact (T.commutes c).symm
  | add F G hF hG => rw [map_add,eval_add,hF,hG,map_add]
  | mul_X F j hF =>
    rw [map_mul,ray_p,eval_mul,hF,eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,map_mul]

theorem ray_one (T : R →ₐ[ℚ] K) (D : ℕ → K) (F : R) :
    (ray T D F).eval 1 = moved T D F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [ray,moved,MvPolynomial.aeval_C,Polynomial.algebraMap_apply,eval_C,MvPolynomial.aeval_C]
  | add F G hF hG => rw [map_add,eval_add,hF,hG,map_add]
  | mul_X F j hF =>
    rw [map_mul,ray_p,eval_mul,hF,eval_add,eval_C,eval_mul,eval_X,one_mul,eval_C,
      map_mul,moved_p]

theorem ray_derivative (T : R →ₐ[ℚ] K) (hD : ∀ i ∉ S, D i = 0) (F : R) :
    derivative (ray T D F) = ∑ i ∈ S, C (D i) * ray T D (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [ray,MvPolynomial.aeval_C,Polynomial.algebraMap_apply,derivative_C]
    simp
  | add F G hF hG =>
    rw [map_add,map_add,hF,hG,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [map_add,map_add,mul_add]
  | mul_X F j hF =>
    change derivative (ray T D (F*p j)) = ∑ i ∈ S, C (D i) * ray T D (pderiv i (F*p j))
    rw [map_mul,derivative_mul,hF,sum_mul]
    simp only [pderiv_mul,map_add,map_mul,mul_add,← mul_assoc,sum_add_distrib]
    congr 1
    rw [ray_p,derivative_add,derivative_C,derivative_mul,derivative_X,derivative_C,mul_zero,one_mul,add_zero,zero_add]
    by_cases hj : j ∈ S
    · rw [sum_eq_single_of_mem j hj,p,pderiv_X_self,map_one,mul_one,mul_comm]
      intro i _ hi
      rw [p,pderiv_X_of_ne hi.symm,map_zero,mul_zero]
    rw [hD _ hj,map_zero,mul_zero]
    symm
    exact sum_eq_zero fun i hi => by
      rw [p,pderiv_X_of_ne (show j ≠ i by rintro rfl; contradiction),map_zero,mul_zero]

variable [IsDomain K] [CharZero K]

theorem ray_const (hD : ∀ i ∉ S, D i = 0) (hf : ∀ i ∈ S, ray T D (pderiv i F) = 0) :
    ray T D F = C (T F) := by
  have hd : derivative (ray T D F) = 0 := by
    rw [ray_derivative T hD]
    exact sum_eq_zero fun i hi => by rw [hf i hi,mul_zero]
  rw [eq_C_of_derivative_eq_zero hd,coeff_zero_eq_eval_zero,ray_zero]

theorem moved_eq (hD : ∀ i ∉ S, D i = 0)
    (hf : ∀ i ∈ S, ∀ j ∈ S, ray T D (pderiv j (pderiv i F)) = 0) :
    moved T D F = T F + ∑ i ∈ S, D i * T (pderiv i F) := by
  let b := ∑ i ∈ S, D i * T (pderiv i F)
  have hd : derivative (ray T D F - X*C b) = 0 := by
    rw [derivative_sub,derivative_mul,derivative_X,derivative_C,mul_zero,one_mul,add_zero,sub_eq_zero,
      ray_derivative T hD,show b = _ from rfl,map_sum]
    exact sum_congr rfl fun i hi => by rw [ray_const hD (hf i hi),map_mul]
  have he := congrArg (eval 1) (eq_C_of_derivative_eq_zero hd)
  rw [eval_sub,ray_one,eval_mul,eval_X,one_mul,eval_C,eval_C,coeff_zero_eq_eval_zero,
    eval_sub,eval_mul,eval_X,zero_mul,sub_zero,ray_zero] at he
  exact sub_eq_iff_eq_add.mp he

theorem moved_quadratic (hD : ∀ i ∉ S, D i = 0)
    (h₂ : ∀ i ∈ S, ∀ j ∈ S, T (pderiv j (pderiv i F)) = 0)
    (h₃ : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, pderiv k (pderiv j (pderiv i F)) = 0) :
    moved T D F = T F + ∑ i ∈ S, D i * T (pderiv i F) := by
  apply moved_eq hD
  intro i hi j hj
  rw [ray_const hD (fun k hk => by rw [h₃ i hi j hj k hk,map_zero]),h₂ i hi j hj,map_zero]

end StanleyM3.Disjoint
