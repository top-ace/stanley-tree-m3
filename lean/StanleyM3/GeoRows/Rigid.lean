module
public import StanleyM3.GeoRows.RigidTrack

/-! Rigidity at the initial cut.  Variation of the first coefficient
would supply a forbidden track. A later variation before the new mark
would put both marked columns on a common affine line. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows
open Polynomial Many
variable {m k d e u w W : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ}

theorem rigid (q : Network k d e u w W A A' E B B' Z J ρ)
    (tracks : ¬constantAt A k → Tracks A E k e u) :
    (∀ i j,Van (k+e) (A i-A j)) ∧ ∃ i,(A i-A' i).coeff (k+e)≠0 := by
  have hc : constantAt A k := by_contra fun h => Rigidity.track_contradiction q (tracks h)
  exact ⟨Rigidity.all_low q hc,Rigidity.charge_needed q hc⟩

end StanleyM3.GeoRows
