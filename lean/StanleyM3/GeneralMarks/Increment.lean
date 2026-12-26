module
public import StanleyM3.Disjoint.Taylor
public import Mathlib.Data.Finsupp.Weight

/-! Higher terms are compared only after the baseline specialization.
The variables of the resulting multivariate polynomial stand for
independent increments. Its coefficient ring contains the baseline
variables, including the cost parameter. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeneralMarks
open Polynomial Finset RTree StanleyM3.Disjoint
open MvPolynomial (pderiv)
variable {K L : Type} [CommRing K] [CommRing L]
variable {T : R →+* K} {S : Finset ℕ} {t : Multiset RTree}
variable {x y : RTree} {i j : ℕ}

def increment (T : R →+* K) (S : Finset ℕ) : R →+* MvPolynomial ℕ K :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (T.comp MvPolynomial.C))
    fun i => MvPolynomial.C (T (p i)) + if i ∈ S then MvPolynomial.X i else 0

theorem increment_p (T : R →+* K) (S : Finset ℕ) (i : ℕ) :
    increment T S (p i) =
      MvPolynomial.C (T (p i)) + if i ∈ S then MvPolynomial.X i else 0 :=
  MvPolynomial.eval₂Hom_X' ..

theorem increment_C (T : R →+* K) (S : Finset ℕ) (a : ℚ) :
    increment T S (MvPolynomial.C a) = MvPolynomial.C (T (MvPolynomial.C a)) :=
  MvPolynomial.eval₂Hom_C ..

theorem increment_map (π : K →+* L) (T : R →+* K) (S : Finset ℕ) (F : R) :
    increment (π.comp T) S F = MvPolynomial.map π (increment T S F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [increment_C,increment_C,MvPolynomial.map_C];rfl
  | add F G h g => rw [map_add,map_add,h,g,map_add]
  | mul_X F k h =>
    rw [map_mul,map_mul,h,increment_p,increment_p,map_mul,map_add,MvPolynomial.map_C]
    split <;> simp only [MvPolynomial.map_X,map_zero,RingHom.comp_apply]

theorem increment_derivative (T : R →+* K) (hi : i ∈ S) (F : R) :
    increment T S (pderiv i F) = pderiv i (increment T S F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.pderiv_C,map_zero,increment_C,MvPolynomial.pderiv_C]
  | add F G h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X F k h =>
    have hk : increment T S (pderiv i (p k)) = pderiv i (increment T S (p k)) := by
      rw [increment_p,map_add,MvPolynomial.pderiv_C,zero_add]
      by_cases he : k=i
      · subst k; rw [ite_eq_left hi,p,MvPolynomial.pderiv_X_self,MvPolynomial.pderiv_X_self,map_one]
      rw [p,MvPolynomial.pderiv_X_of_ne he,map_zero]
      split
      · rw [MvPolynomial.pderiv_X_of_ne he]
      rw [map_zero]
    change increment T S (pderiv i (F*p k)) = pderiv i (increment T S (F*p k))
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,h,hk,map_mul,MvPolynomial.pderiv_mul]

/-- Equality of every marked coefficient of total degree at least two.
The multiplicity vector includes repeated marks. -/
def Higher (T : R →+* K) (t : Multiset RTree) (S : Finset ℕ) : Prop :=
  ∀ x ∈ t, ∀ y ∈ t, ∀ n : ℕ →₀ ℕ, 2 ≤ n.degree →
    (increment T S x.Q).coeff n = (increment T S y.Q).coeff n

theorem Higher.map (h : Higher T t S) (π : K →+* L) : Higher (π.comp T) t S := by
  intro x hx y hy n hn
  rw [increment_map,increment_map,MvPolynomial.coeff_map,MvPolynomial.coeff_map,h x hx y hy n hn]

theorem Higher.second (h : Higher T t S) (hx : x ∈ t) (hy : y ∈ t)
    (hi : i ∈ S) (hj : j ∈ S) :
    increment T S (pderiv j (pderiv i (x.Q-y.Q))) = 0 := by
  rw [increment_derivative T hj,increment_derivative T hi,map_sub]
  apply MvPolynomial.ext
  intro n
  rw [MvPolynomial.coeff_pderiv,MvPolynomial.coeff_pderiv,
    AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,h x hx y hy _ ?_,sub_self,zero_mul,zero_mul,
    AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  rw [map_add,map_add,Finsupp.degree_single,Finsupp.degree_single]
  omega

variable [Algebra ℚ K]

theorem along (T : R →ₐ[ℚ] K) {D : ℕ → K} (hd : ∀ i ∉ S, D i=0) (F : R) :
    ray T D F =
      MvPolynomial.eval₂Hom C (fun i => X * C (D i)) (increment T.toRingHom S F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [increment_C,MvPolynomial.eval₂Hom_C,ray,MvPolynomial.aeval_C,
      Polynomial.algebraMap_apply]
    exact congrArg C (T.commutes a).symm
  | add F G h g => rw [map_add,map_add,h,g,map_add]
  | mul_X F k h =>
    rw [map_mul,map_mul,h,ray_p,increment_p,map_mul,map_add,MvPolynomial.eval₂Hom_C]
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk,MvPolynomial.eval₂Hom_X'];rfl
    rw [ite_eq_right hk,hd k hk,map_zero,mul_zero,map_zero];rfl

theorem Higher.moved {T : R →ₐ[ℚ] K} [CharZero K] [IsDomain K]
    (h : Higher T.toRingHom t S) (hx : x ∈ t) (hy : y ∈ t)
    {D : ℕ → K} (hd : ∀ i ∉ S, D i=0) :
    moved T D (x.Q-y.Q) = T (x.Q-y.Q) + ∑ i ∈ S, D i * T (pderiv i (x.Q-y.Q)) := by
  apply moved_eq hd
  intro i hi j hj
  rw [along T hd,h.second hx hy hi hj,map_zero]

end StanleyM3.GeneralMarks
