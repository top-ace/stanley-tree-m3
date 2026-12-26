module
public import StanleyM3.GeoRows.Columns
public import StanleyM3.GeoRows.Sheet

/-! The geometric input for an immediate mismatch with at least four
large branches. All rows are read at the same rational specialization. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows
open RTree Many
variable {a m s c k w H d e δ : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree}

theorem geometry (q : Cross.Mismatch a m s c k w H k d e δ l h v v' x y W P)
    (hm : 4 ≤ m) : Many.GeoInput a k d δ x y := by
  obtain ⟨ξ,ha,hz,hw⟩ := rational_point q
  obtain ⟨u,hs⟩ := selected q hm hz hw
  exact ⟨fun _ => ξ,u,_,hs,gap_short q ξ,ha,initial_mark q ξ,new_mark q ξ,
    common_factor q ξ,vary q ξ,earlier q ξ⟩

end StanleyM3.GeoRows
