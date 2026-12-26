module
public import StanleyM3.Centroid.Descendants
public import StanleyM3.Centroid.Profiles

/-! The graph-theoretic part of the centroid interval lemma. In a tree rooted
at a centroid, the order multiset of its proper descendants is exactly the
graph's single-edge split multiset. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Centroid

open SimpleGraph Cuts RTree
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] {F : SimpleGraph V} {G : SimpleGraph W}
variable {u : V} {x y z : RTree}

/-- The branch sizes needed in the comparison, including multiplicities.
The parameter c is zero when no strictly smaller split occurs. -/
structure Bounds (x : RTree) (a m c : ℕ) : Prop where
  le : ∀ z ∈ x.children, z.order ≤ a
  count : (x.children.filter (fun z => z.order = a)).card = m
  small : ∀ z ∈ x.children, z.order < a → z.order ≤ c
  grand : ∀ z ∈ x.children, ∀ w ∈ z.children, w.order ≤ c

theorem descendants_splits (ho : IsCentroid F u) (hx : Represents F u x) :
    (descendants x).map order = splits F := by
  apply Multiset.ext.mpr
  intro j
  apply Nat.cast_injective (R := ℚ)
  rw [← coeff_P, ← hx.agrees.2.2.1, coeff_cutP_centroid hx.agrees.1 ho]

theorem order_mem (hs : (descendants x).map order = splits F) (hz : z ∈ descendants x) :
    z.order ∈ splits F :=
  hs ▸ Multiset.mem_map.mpr ⟨z, hz, rfl⟩

theorem order_le (hs : (descendants x).map order = splits F) (hz : z ∈ descendants x) :
    z.order ≤ a F := Multiset.le_sup (order_mem hs hz)

theorem smaller_le {j : ℕ} (hj : j ∈ splits F) (h : j < a F) : j ≤ c F :=
  Multiset.le_sup (Multiset.mem_filter.mpr ⟨hj, h⟩)

theorem child_count (hs : (descendants x).map order = splits F) :
    (x.children.filter (fun z => z.order = a F)).card = m F := by
  have hn : a F ∉ (x.children.bind descendants).map order := by
    intro ha
    obtain ⟨w, hw, he⟩ := Multiset.mem_map.mp ha
    obtain ⟨v, hv, hw⟩ := Multiset.mem_bind.mp hw
    exact ((descendant_lt hw).trans_le (order_le hs (child_mem hv))).ne he
  unfold m
  rw [← hs, descendants_eq, Multiset.map_add, Multiset.count_add,
    Multiset.count_eq_zero.mpr hn, add_zero, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr (fun _ _ => eq_comm))

theorem centroid_bounds (ho : IsCentroid F u) (hx : Represents F u x) :
    Bounds x (a F) (m F) (c F) := by
  have hs := descendants_splits ho hx
  refine ⟨fun _ hz => order_le hs (child_mem hz), child_count hs,
    fun _ hz => smaller_le (order_mem hs (child_mem hz)), ?_⟩
  intro z hz w hw
  exact smaller_le (order_mem hs (below_child hz (child_mem hw)))
    ((child_lt hw).trans_le (order_le hs (child_mem hz)))

theorem parameters_eq (hF : F.IsTree) (hG : G.IsTree) (hU : cutU F = cutU G) :
    a F = a G ∧ m F = m G ∧ c F = c G := by
  have hs := splits_eq hF hG hU
  have ha : a F = a G := congrArg Multiset.sup hs
  refine ⟨ha, by rw [m, hs, ha]; rfl, ?_⟩
  unfold c
  congr 1
  rw [hs]
  exact Multiset.filter_congr fun _ _ => by rw [ha]

/-- Root the two graphs at their respective unique centroids. -/
theorem comparison (hF : F.IsTree) (hG : G.IsTree) (hm : 3 ≤ m F) (hU : cutU F = cutU G) :
    ∃ (u : V) (v : W) (x y : RTree),
      IsCentroid F u ∧ IsCentroid G v ∧
      Represents F u x ∧ Represents G v y ∧ x.order = y.order ∧ x.U = y.U ∧
      Bounds x (a F) (m F) (c F) ∧ Bounds y (a F) (m F) (c F) := by
  obtain ⟨ha, hm', hc⟩ := parameters_eq hF hG hU
  obtain ⟨u, hu, _⟩ := unique_centroid hF hm
  obtain ⟨v, hv, _⟩ := unique_centroid hG (hm.trans_eq hm')
  obtain ⟨x, hx⟩ := from_graph F u hF
  obtain ⟨y, hy⟩ := from_graph G v hG
  refine ⟨u, v, x, y, hu, hv, hx, hy, ?_, ?_, centroid_bounds hu hx, ?_⟩
  · rw [← hx.agrees.2.1, ← hy.agrees.2.1, card_eq hF hG hU]
  · rw [← hx.agrees.2.2.2, ← hy.agrees.2.2.2, hU]
  rw [ha, hm', hc]
  exact centroid_bounds hv hy

theorem window (hF : F.IsTree) (hG : G.IsTree) (hm : 3 ≤ m F) (hU : cutU F = cutU G) :
    ∃ (u : V) (v : W) (x y : RTree),
      Represents F u x ∧ Represents G v y ∧ x.order = y.order ∧ x.U = y.U ∧
      Bounds x (a F) (m F) (c F) ∧ Bounds y (a F) (m F) (c F) := by
  obtain ⟨u, v, x, y, _, _, h⟩ := comparison hF hG hm hU
  exact ⟨u, v, x, y, h⟩

end StanleyM3.Centroid
