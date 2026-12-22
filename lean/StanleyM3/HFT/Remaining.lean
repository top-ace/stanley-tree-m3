module
public import StanleyM3.HFT.Balanced
@[expose] public section
noncomputable section
namespace StanleyM3.HFT
open RTree High Unused

/-- The secondary index is a maximum, hence is attained. -/
theorem secondary_index {f : R} {r : ℕ} {s t : Multiset RTree}
    (b : Bags f r s t) (hr : 1 < r) :
    ∃ j, Sizes r j s t ∧ Attained r j s t := by
  classical
  obtain ⟨x,hx,ho⟩ := b.occurs
  have hn : x.children ≠ 0 := by
    intro he
    have h := order_node x.children
    rw [node_children,he,total_zero,ho] at h
    omega
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hn
  let F := fun i => Attained r i s t
  let j := Nat.findGreatest F (r-1)
  have ha : F z.order := ⟨x,hx,Or.inr ⟨ho,z,hz,rfl⟩⟩
  have hl : z.order ≤ r-1 := Nat.le_sub_one_of_lt ((child_lt hz).trans_eq ho)
  have hj : z.order ≤ j := Nat.le_findGreatest hl ha
  have hu : j ≤ r-1 := Nat.findGreatest_le _
  refine ⟨j,⟨z.order_pos.trans_le hj,by omega,?_⟩,Nat.findGreatest_spec hl ha⟩
  intro y hy
  rcases (b.bound y hy).eq_or_lt with h|h
  · refine Or.inl ⟨h,?_⟩
    intro w hw
    exact Nat.le_findGreatest (Nat.le_sub_one_of_lt ((child_lt hw).trans_eq h))
      (show F w.order from ⟨y,hy,Or.inr ⟨h,w,hw,rfl⟩⟩)
  exact Or.inr (Nat.le_findGreatest (Nat.le_sub_one_of_lt h)
    (show F y.order from ⟨y,hy,Or.inl rfl⟩))

/-- Phase I interface. Any failure of HFT yields precisely the remaining
range of §3, without assuming an index, an extremal pair, or any bags. -/
theorem remaining {f : R} {r : ℕ} (hf : Factor f r) {x y : RTree}
    (hne : x ≠ y) (he : x.order = y.order) (hd : f ∣ x.P - y.P)
    (fail : ∀ z : RTree, z.order = r → ¬ Associated f z.U) :
    4 < r ∧ ∃ (j : ℕ) (s t : Multiset RTree), Bags f r s t ∧
      Sizes r j s t ∧ Attained r j s t ∧ 2*j < r := by
  obtain ⟨s,t,hb⟩ := bags hf hne he hd fail
  have hr := lt_of_not_ge fun h => small hf h hb
  obtain ⟨j,hs,ha⟩ := secondary_index hb (by omega)
  refine ⟨hr,j,s,t,hb,hs,ha,?_⟩
  rcases lt_trichotomy (2*j) r with h|h|h
  · exact h
  · exact (balanced hf hb hs h ha).elim
  exact (noquad hf hb hs h ha).elim

end StanleyM3.HFT
