module
public import StanleyM3.HFT.Row1
public import StanleyM3.HFT.Row2
public import StanleyM3.HFT.Row3
public import StanleyM3.HFT.Row4
public import StanleyM3.HFT.Row5
public import StanleyM3.HFT.Row6
public import StanleyM3.HFT.Row7
public import StanleyM3.HFT.Row8
@[expose] public section
noncomputable section
namespace StanleyM3.HFT
open StanleyM3.HFT.Small RTree

theorem Bags.swap {f : R} {r : ℕ} {s t : Multiset RTree} (h : Bags f r s t) :
    Bags f r t s where
  left_ne := h.right_ne
  right_ne := h.left_ne
  disjoint := h.disjoint.symm
  same := h.same.symm
  bound := by rw [add_comm]; exact h.bound
  occurs := by rw [add_comm]; exact h.occurs
  eq := h.eq.symm
  product := h.product.symm
  nonzero := h.nonzero

theorem small_left {f : R} {r : ℕ} (hf : Factor f r) (hr : r ≤ 4)
    {s t : Multiset RTree} (h : Bags f r s t) (x : RTree) (hx : x ∈ s)
    (ho : x.order = r) : False := by
  subst r
  rcases class4 x hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [order1] at hf h
    exact row1.exclude hf h hx
  · rw [order2] at hf h
    exact row2.exclude hf h hx
  · rw [order3] at hf h
    exact row3.exclude hf h hx
  · rw [order4] at hf h
    exact row4.exclude hf h hx
  · rw [order5] at hf h
    exact row5.exclude hf h hx
  · rw [order6] at hf h
    exact row6.exclude hf h hx
  · rw [order7] at hf h
    exact row7.exclude hf h hx
  · rw [order8] at hf h
    exact row8.exclude hf h hx

/-- HFT, Lemma 'Small indices'. -/
theorem small {f : R} {r : ℕ} (hf : Factor f r) (hr : r ≤ 4)
    {s t : Multiset RTree} (h : Bags f r s t) : False := by
  obtain ⟨x,hx,ho⟩ := h.occurs
  rcases Multiset.mem_add.mp hx with h1|h2
  · exact small_left hf hr h x h1 ho
  · exact small_left hf hr h.swap x h2 ho

/-- Homogeneous Factor Theorem for every factor of largest index at most four. -/
theorem hft_small {f : R} {r : ℕ} (hf : Factor f r) (hr : r ≤ 4) {x y : RTree}
    (hne : x ≠ y) (he : x.order = y.order) (hd : f ∣ x.P - y.P) :
    ∃ z : RTree, z.order = r ∧ Associated f z.U := by
  by_contra! fail
  obtain ⟨s,t,h⟩ := bags hf hne he hd fail
  exact small hf hr h

end StanleyM3.HFT
