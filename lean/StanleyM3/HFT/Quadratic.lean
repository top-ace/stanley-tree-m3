module
public import StanleyM3.HFT.TwoFactors
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

variable {c e β γ : K} {P Q : K[X]} {n : ℕ}

def Quad (u v : E) (c β γ : K) : Prop :=
  v = algebraMap K E (-(c^2)⁻¹) * u^2 + algebraMap K E β * u + algebraMap K E γ

theorem Two.quadratic (h : Two (curve A B u v) u n c P Q) :
    ∃ β γ : K, Quad u v c β γ := by
  refine ⟨(c^2)⁻¹ * (P.eval 0 + Q.eval 0) - B.eval 0,
    -(c^2)⁻¹ * (P.eval 0 * Q.eval 0) - A.eval 0,?_⟩
  have he := congrArg (Polynomial.eval 0) h.eq
  simp only [curve,edge,eval_add,eval_sub,eval_mul,eval_C,← coeff_zero_eq_eval_zero,
    coeff_map] at he
  unfold Quad
  simp only [map_sub,map_add,map_mul,map_neg,← coeff_zero_eq_eval_zero] at *
  linear_combination he

theorem coefficients (hu : Transcendental K u) {a b c a' b' c' : K}
    (h : algebraMap K E a * u^2 + algebraMap K E b * u + algebraMap K E c =
      algebraMap K E a' * u^2 + algebraMap K E b' * u + algebraMap K E c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have he : C a * X^2 + C b * X + C c = C a' * X^2 + C b' * X + C c' := by
    apply transcendental_iff_injective.mp hu
    simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,h]
  have hh := fun i => congrArg (fun f : K[X] => f.coeff i) he
  refine ⟨?_,?_,?_⟩
  · simpa [coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using hh 2
  · simpa [coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using hh 1
  · simpa [coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using hh 0

theorem Quad.unique (hu : Transcendental K u) {β' γ' : K}
    (h : Quad u v c β γ) (h' : Quad u v e β' γ') :
    (e = c ∨ e = -c) ∧ β = β' ∧ γ = γ' := by
  obtain ⟨he,hb,hg⟩ := coefficients hu (Eq.trans (Eq.symm h) h')
  exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp (inv_injective (neg_injective he)).symm,hb,hg⟩

theorem Two.flip {f : E[X]} (h : Two f u n c P Q) : Two f u n (-c) Q P where
  nz := neg_ne_zero.mpr h.nz
  pos := h.pos
  dp := h.dq
  dq := h.dp
  lp := h.lq
  lq := by rw [h.lp,neg_neg]
  eq := by rw [neg_sq,mul_comm (edge Q u),← h.eq]

theorem oriented (hu : Transcendental K u) (hq : Quad u v c β γ)
    (h : Two (curve A B u v) u n e P Q) :
    ∃ P Q : K[X], Two (curve A B u v) u n c P Q := by
  obtain ⟨_,_,hq'⟩ := h.quadratic
  rcases (hq.unique hu hq').1 with h'|h'
  · subst e
    exact ⟨P,Q,h⟩
  · subst e
    exact ⟨Q,P,by simpa only [neg_neg] using h.flip⟩
end StanleyM3.HFT.Branch
