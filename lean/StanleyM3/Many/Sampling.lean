module
public import StanleyM3.Many.Terms

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {p q r' v w z : T} {s t : ℚ}

/-- Pointwise accuracy at rational arguments detects all coefficients.
No division by any nonconstant polynomial in the parameter is used. -/
theorem sample {F : T[X]} (h : ∀ r : ℚ, Van n (F.eval (C r))) :
    C (X^n : T) ∣ F := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have h₀ : F.map constantCoeff = (0:T) := by
      apply Polynomial.funext
      intro r
      have hh := congrArg id (eval_map_apply (p:=F) constantCoeff (C r))
      simp only [id_eq,constantCoeff_apply,coeff_C_zero] at hh
      rw [hh,eval_zero]
      exact (h r).at_zero (by omega)
    have hd : C (X:T) ∣ F := (C_dvd_iff_dvd_coeff _ _).mpr fun i => by
      rw [X_dvd_iff,← constantCoeff_apply,← coeff_map,h₀,coeff_zero]
    obtain ⟨G,rfl⟩ := hd
    rw [pow_succ',map_mul]
    refine mul_dvd_mul (dvd_refl _) (ih ?_)
    intro r
    have hh := h r
    rw [eval_mul,eval_C,Van,pow_succ'] at hh
    exact (mul_dvd_mul_iff_left X_ne_zero).mp hh

theorem sampled {F : T[X]} (h : ∀ r : T, Van n (F.eval r)) (k : ℕ) :
    Van n (F.coeff k) := (C_dvd_iff_dvd_coeff _ _).mp (sample (fun r => h (C r))) k

theorem lipschitz {F : T[X]} (h : ∀ r : T, Van n (F.eval r)) (hp : Van k (p-q)) :
    Van (n+k) (F.eval p-F.eval q) := by
  obtain ⟨G,rfl⟩ := sample (fun r => h (C r))
  rw [eval_mul,eval_mul,eval_C,eval_C,← mul_sub]
  apply Van.scale
  exact hp.dvd.trans (sub_dvd_eval_sub _ _ _)

end StanleyM3.Many
