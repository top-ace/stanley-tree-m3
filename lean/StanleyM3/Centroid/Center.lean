module
public import StanleyM3.Centroid.Branches

/-! Descending into an overweight branch strictly decreases its size.
At a centroid, every edge points away into a smaller side, even in the
case where the edge itself is a bisection. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Centroid

open SimpleGraph Finset Cuts
open scoped Classical

variable {V : Type} [Fintype V] {F : SimpleGraph V} {u v w x y z : V}

omit [Fintype V] in
theorem avoid_edge {H : SimpleGraph V} (h : H ≤ F) (hu : ¬ H.Reachable y u)
    (hyz : H.Reachable y z) (v : V) : (F.deleteEdges {s(u,v)}).Reachable y z := by
  rw [reachable_iff_reflTransGen] at hyz
  induction hyz with
  | refl => exact .rfl
  | @tail z w hz hzw ih =>
    have hr : H.Reachable y z := by rwa [reachable_iff_reflTransGen]
    have hne : s(z,w) ≠ s(u,v) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hu hr
      exact hu (hr.trans hzw.reachable)
    exact ih.trans (deleteEdges_adj.mpr ⟨h hzw, hne⟩).reachable

theorem toward (hF : F.Connected) (hx : x ≠ u) :
    ∃ v, F.Adj u v ∧ x ∈ branch F u v := by
  have hr := hF.preconnected u x
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact (hx rfl).elim
  | @tail z w _ hzw ih =>
    by_cases hz : z = u
    · exact ⟨w, hz ▸ hzw, tip_mem ..⟩
    obtain ⟨v, huv, hv⟩ := ih hz
    have hne : s(z,w) ≠ s(u,v) := fun he =>
      (Sym2.eq_iff.mp he).elim (fun h => hz h.1) (fun h => hx h.2)
    exact ⟨v, huv, mem_branch.mpr ((mem_branch.mp hv).trans
      (deleteEdges_adj.mpr ⟨hzw, hne⟩).reachable)⟩

theorem branch_strict (hF : F.IsTree) (hxy : F.Adj x y)
    (hu : u ∉ branch F x y) (hx : x ≠ u) (hv : x ∈ branch F u v) :
    (branch F x y).card < (branch F u v).card := by
  apply card_lt_card
  refine ⟨?_, fun hh => base_notMem hF hxy (hh hv)⟩
  intro z hz
  have hne : s(x,y) ≠ s(u,v) := by
    intro he
    rcases Sym2.eq_iff.mp he with h | h
    · exact hx h.1
    exact hu (h.2 ▸ tip_mem F x y)
  have hr := avoid_edge (deleteEdges_le _) (mt mem_branch.mpr hu) (mem_branch.mp hz) v
  exact mem_branch.mpr (((mem_branch.mp hv).trans
    (deleteEdges_adj.mpr ⟨hxy, hne⟩).reachable).trans hr)

theorem branch_next (hF : F.IsTree) (huv : F.Adj u v) (hvw : F.Adj v w) (hw : w ≠ u) :
    (branch F v w).card < (branch F u v).card := by
  refine branch_strict hF hvw ?_ huv.ne.symm (tip_mem ..)
  apply (opposite hF hvw).mp
  have hne : s(v,u) ≠ s(w,v) := fun he =>
    (Sym2.eq_iff.mp he).elim (fun h => hvw.ne h.1) (fun h => hw h.2.symm)
  exact mem_branch.mpr (deleteEdges_adj.mpr ⟨huv.symm, hne⟩).reachable

/-- Choosing the least possible oversized branch makes a second step impossible. -/
theorem exists_centroid (hF : F.IsTree) : ∃ u, IsCentroid F u := by
  by_contra! h
  unfold IsCentroid at h
  push Not at h
  let large (n : ℕ) := ∃ u v, F.Adj u v ∧ Fintype.card V < 2 * n ∧
    (branch F u v).card = n
  have hl : ∃ n, large n := by
    obtain ⟨u⟩ := hF.connected.nonempty
    obtain ⟨v, huv, hv⟩ := h u
    exact ⟨_, u, v, huv, hv, rfl⟩
  obtain ⟨u, v, huv, hv, hs⟩ := Nat.find_spec hl
  obtain ⟨w, hvw, hw⟩ := h v
  have hne : w ≠ u := by
    intro he
    subst w
    have := branch_add hF huv
    omega
  have hmin := Nat.find_min' hl (show large (branch F v w).card from ⟨v, w, hvw, hw, rfl⟩)
  exact (branch_next hF huv hvw hne).not_ge (hs.trans_le hmin)

theorem incident_split (hF : F.IsTree) (ho : IsCentroid F u) (huv : F.Adj u v) :
    split F s(u,v) = (branch F u v).card := by
  have := branch_add hF huv
  have := ho v huv
  rw [split_mk, min_eq_left (by omega)]

/-- A nonincident edge cuts off strictly fewer vertices than a branch at the centroid. -/
theorem nonincident_lt (hF : F.IsTree) (ho : IsCentroid F u) (hxy : F.Adj x y)
    (hu : u ∉ branch F x y) (hx : x ≠ u) :
    (branch F x y).card < a F ∧ 2 * (branch F x y).card < Fintype.card V := by
  obtain ⟨v, huv, hv⟩ := toward hF.connected hx
  have hs := branch_strict hF hxy hu hx hv
  have ha := split_le (F.mem_edgeSet.mpr huv)
  rw [incident_split hF ho huv] at ha
  have := ho v huv
  exact ⟨hs.trans_le ha, by omega⟩

theorem outward_split (hF : F.IsTree) (ho : IsCentroid F u) (hxy : F.Adj x y)
    (hu : u ∉ branch F x y) : split F s(x,y) = (branch F x y).card := by
  by_cases hx : x = u
  · subst x
    exact incident_split hF ho hxy
  have hl := (nonincident_lt hF ho hxy hu hx).2
  have := branch_add hF hxy
  rw [split_mk, min_eq_left (by omega)]

theorem maximizing_incident (hF : F.IsTree) (ho : IsCentroid F u) {e : Sym2 V}
    (he : e ∈ F.edgeSet) (ha : split F e = a F) :
    ∃ v, F.Adj u v ∧ e = s(u,v) ∧ (branch F u v).card = a F := by
  obtain ⟨x, y, hxy, rfl, hu⟩ := orient hF u he
  rw [outward_split hF ho hxy hu] at ha
  have hx : x = u := by
    by_contra hne
    exact (nonincident_lt hF ho hxy hu hne).1.ne ha
  subst x
  exact ⟨y, hxy, rfl, ha⟩

/-- Two distinct centroid vertices would have to span every maximizing edge. -/
theorem unique_centroid (hF : F.IsTree) (hm : 3 ≤ m F) : ∃! u, IsCentroid F u := by
  obtain ⟨u, hu⟩ := exists_centroid hF
  refine ⟨u, hu, ?_⟩
  intro v hv
  by_contra hne
  have hs : (F.edgeFinset.filter fun e => a F = split F e) ⊆ {s(u,v)} := by
    intro e he
    obtain ⟨he, ha⟩ := mem_filter.mp he
    obtain ⟨y, _, hy, _⟩ := maximizing_incident hF hu (mem_edgeFinset.mp he) ha.symm
    obtain ⟨z, _, hz, _⟩ := maximizing_incident hF hv (mem_edgeFinset.mp he) ha.symm
    have h := (Sym2.eq_iff.mp (hy.symm.trans hz)).resolve_left (fun h => hne h.1.symm)
    rw [mem_singleton, hy, h.2]
  have h := card_le_card hs
  rw [card_singleton, ← count_splits] at h
  unfold m at hm
  omega

end StanleyM3.Centroid
