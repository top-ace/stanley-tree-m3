module
public import StanleyM3.Interpolation.Residues
public import StanleyM3.Conic.Main
@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}

variable {Δ : ℕ}
variable {x d : Fin m → Conic.O} {H W Q V : Conic.O[X]} {z : Conic.O}

/-- The opposite pair directly from the residue row (resweights)
and a regular quadratic interpolant, with no power sum assumptions. -/
theorem coniclift (h : Residues x d H z Δ n)
    (hvar : ∃ i j,red _ (x i) ≠ red _ (x j))
    (hu : ∃ i,red _ (d i)≠0)
    (hW : ∀ i,W.eval (x i)=d i^2)
    (hQ : Q.natDegree≤2) (hV : W=Q+C (t _^n)*V) :
    ∃ i j,i≠j ∧ red _ (d i)≠0 ∧
      ∃ r : ℕ,t _^r ∣ x i-x j ∧ PowerSeries.coeff r (x i-x j)≠0 ∧
        t _^(r+n) ∣ d i+d j := by
  simp only [red,← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hvar hu ⊢
  exact Conic.coniclift h.size h.positive h.distinct hvar hu h.all h.low h.front hW hQ hV

end StanleyM3.Interpolation
