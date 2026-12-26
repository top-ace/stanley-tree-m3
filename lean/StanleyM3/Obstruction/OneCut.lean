module
public import StanleyM3.Obstruction.LastColumn
public import StanleyM3.Obstruction.Forced

/-! The common single-edge table, §2 Theorem onecut. The conclusion
uses the actual proper-descendant counts of every maximal branch on
both sides of an M3 comparison. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open RTree

theorem Candidates.impossible (g : Candidates) : False := by
  obtain ⟨_,h,_⟩ := g.lastcol
  exact h.impossible

/-- In a comparison all 2m largest branches have the same proper
descendant counts in every order 1 ≤ j < a. -/
theorem onecut {a m s c : ℕ} {l h u v : Multiset RTree}
    (q : M3.Comparison a m s c l h u v) : Path.Table (l+h) a := by
  by_contra hn
  obtain ⟨k,r,he,x,y,hp⟩ := HighCol.paired_endpoints q hn
  exact Candidates.impossible ⟨a,m,s,c,k,r,l,h,u,v,x,y,q,he,hp⟩

end StanleyM3.Obstruction
