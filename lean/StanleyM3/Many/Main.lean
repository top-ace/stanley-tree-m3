module
public import StanleyM3.Many.Quotients
public import StanleyM3.GeoRows.Main
public import StanleyM3.GeoRows.Rigid
public import StanleyM3.Track.Main
@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

/-- At the initial cut the two recovered columns yield the same
opposite pair, impossible for the new marked row. -/
theorem Network.impossible {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
    {w W : ℕ} (q : Network k d e u w W A A' E B B' Z J ρ) : False := by
  obtain ⟨h,i,hi⟩ := GeoRows.rigid q (Track.affine q)
  obtain ⟨j,hij,hpair⟩ := Track.opposite q h hi
  exact q.reflect_pair hij hi hpair

open RTree M3 StanleyM3.Path
open Cross (Mismatch heights orders underneath)
variable {s w H J δ : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {τ : ℕ → ℚ} {t : RTree}
variable (q : Mismatch a m s c k w H J d e δ l h v v' x y W P)
include q

theorem impossible (hm : 4 ≤ m) : False := by
  rcases q.endpoint.eq_or_lt with hJ|hJ
  · subst J
    obtain ⟨τ,μ,ρ,g⟩ := GeoRows.geometry q hm
    obtain ⟨w',W',hn⟩ := (scene q g).network
    exact hn.impossible
  exact late q hm hJ

end StanleyM3.Many
