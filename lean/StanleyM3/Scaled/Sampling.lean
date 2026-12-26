module
public import StanleyM3.Interpolation.Affine
public import Mathlib.Algebra.CharZero.Infinite

/-! Detect coefficient bounds by sampling constant elements of the
coefficient field.  The same test in two variables recovers an integral
quotient and its independence of the translated variable. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Scaled
open Polynomial Finset Interpolation
open scoped Classical
variable {F : Type*} [Field F] [CharZero F]
variable {m n c u L w f : ℕ} {i b : Fin m}

variable {A A' E M D η τ y z : Fin m → PowerSeries F}
variable {H Q P : (PowerSeries F)[X]} {a : F}

theorem sample (h : ∀ a : F,t F^n ∣ P.eval (PowerSeries.C a)) : C (t F^n) ∣ P := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    have he : P.map (red F)=0 := by
      apply Polynomial.funext
      intro a
      have hh := congrArg id (eval_map_apply (p:=P) (red F) (PowerSeries.C a))
      simp only [id_eq,red,PowerSeries.constantCoeff_C] at hh
      rw [red,hh,eval_zero]
      exact PowerSeries.X_dvd_iff.mp ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans (h a))
    obtain ⟨Q,hQ⟩ := (red_zero P).mp he
    rw [pow_succ',map_mul,hQ]
    apply mul_dvd_mul (dvd_refl _)
    apply ih
    intro a
    have hv := h a
    rw [hQ,eval_mul,eval_C,pow_succ'] at hv
    exact (mul_dvd_mul_iff_left t_nonzero).mp hv

theorem sample_two {R : (PowerSeries F)[X][X]}
    (h : ∀ a b : PowerSeries F,t F^n ∣ (R.eval (C a)).eval b) :
    C (C (t F^n)) ∣ R := by
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro i
  apply sample
  intro b
  let φ := evalRingHom (PowerSeries.C b)
  have hh : C (t F^n) ∣ R.map φ := by
    apply sample
    intro a
    have he := eval_map_apply (p:=R) φ (C (PowerSeries.C a))
    rw [show φ (C (PowerSeries.C a))=PowerSeries.C a from eval_C] at he
    rw [he]
    exact h _ _
  have he := (C_dvd_iff_dvd_coeff ..).mp hh i
  rw [coeff_map] at he
  exact he

theorem variation_bound {a b : PowerSeries F} (h : ∀ x,t F^n ∣ P.eval x)
    (ha : t F^L ∣ a-b) : t F^(n+L) ∣ P.eval a-P.eval b := by
  obtain ⟨Q,hQ⟩ := sample (fun c => h (PowerSeries.C c))
  rw [hQ,eval_mul,eval_mul,eval_C,eval_C,← mul_sub,pow_add]
  exact mul_dvd_mul (dvd_refl _) (ha.trans (sub_dvd_eval_sub ..))

/-- Outer variable X, inner variable Z. -/
def Normal (n L : ℕ) (R : (PowerSeries F)[X][X]) : Prop :=
  ∃ (B : (PowerSeries F)[X]) (G : (PowerSeries F)[X][X]),
    R=C (C (t F^n))*(C B+C (C (t F^L))*G)

theorem normal_of_bounds {R : (PowerSeries F)[X][X]}
    (hl : ∀ a b : PowerSeries F,t F^n ∣ (R.eval (C a)).eval b)
    (hh : ∀ a b : PowerSeries F,
      t F^(n+L) ∣ (R.eval (C a)).eval b-(R.eval (C 0)).eval b) : Normal n L R := by
  obtain ⟨U,hU⟩ := sample_two hl
  have he : C (C (t F^L)) ∣ U-C (U.eval (C 0)) := by
    apply sample_two
    intro a b
    rw [eval_sub,eval_C,eval_sub]
    have hv := hh a b
    simp only [hU,eval_mul,eval_C,← mul_sub,pow_add] at hv
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ t_nonzero)).mp hv
  obtain ⟨G,hG⟩ := he
  exact ⟨U.eval (C 0),G,by rw [hU,← hG];ring⟩

end StanleyM3.Scaled
