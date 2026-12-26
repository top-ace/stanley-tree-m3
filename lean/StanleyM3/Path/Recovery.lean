module
public import StanleyM3.Path.Positions

/-! Recovery from the ordered upper trees. Removing a known frame is
injective even if several of its children coincide with the path child. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree
open scoped Classical

variable {x y z w : RTree} {i j k d L : ℕ}

theorem previous (hj : Present x j) (hp : 0 < j) : ∃ i, Consecutive x i j := by
  let S := (Finset.range j).filter (Present x)
  have h : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, present_zero x⟩⟩
  have hh := Finset.mem_filter.mp (S.max'_mem h)
  exact ⟨S.max' h, hh.2, hj, Finset.mem_range.mp hh.1, fun d hd hd' h' =>
    hd.not_ge (Finset.le_max' S d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd', h'⟩))⟩

structure SameThrough (x y : RTree) (L : ℕ) : Prop where
  order : x.order = y.order
  present : ∀ j ≤ L, Present x j ↔ Present y j
  upper : ∀ j ≤ L, 0 < j → Present x j → Path.upper x j = Path.upper y j

theorem SameThrough.symm (h : SameThrough x y L) : SameThrough y x L :=
  ⟨h.order.symm, fun j hj => (h.present j hj).symm, fun j hj hp hy =>
    (h.upper j hj hp ((h.present j hj).mpr hy)).symm⟩

theorem SameThrough.mono (h : SameThrough x y L) (hk : k ≤ L) : SameThrough x y k :=
  ⟨h.order, fun j hj => h.present j (hj.trans hk), fun j hj => h.upper j (hj.trans hk)⟩

theorem SameThrough.consecutive (h : SameThrough x y L) (hj : j ≤ L)
    (hc : Consecutive x i j) : Consecutive y i j := by
  obtain ⟨hi, hp, hij, hn⟩ := hc
  exact ⟨(h.present i (hij.le.trans hj)).mp hi, (h.present j hj).mp hp, hij,
    fun d hd hd' => mt (h.present d (hd'.le.trans hj)).mpr (hn d hd hd')⟩

/-- The ordered upper types recover the entire sequence of segments. -/
theorem SameThrough.route_eq (h : SameThrough x y L) (hj : j ≤ L) (hb : 2*j ≤ x.order) :
    route x j = route y j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hp : Present x j
    · by_cases h0 : j = 0
      · simp [h0]
      have hj' := Nat.pos_of_ne_zero h0
      obtain ⟨i, hc⟩ := previous hp hj'
      have hij := hc.2.2.1
      obtain ⟨w, hw, _, _, h1⟩ := segment hc (by omega)
      obtain ⟨z, hz, _, _, h2⟩ := segment (h.consecutive hj hc) (by rw [← h.order]; omega)
      have hr := ih i hij (by omega) (by omega)
      have e := h.upper j hj hj' hp
      rw [h1, h2, hr] at e
      rw [hw, hz, hr, plug_injective _ e]
    · have hn : ¬ Present y j := mt (h.present j hj).mpr hp
      simp [route, hp, hn]

theorem exists_large_child (h : Present x d) (hp : 0 < d) :
    ∃ z ∈ x.children, x.order ≤ d + z.order := by
  obtain ⟨p, y, hs, rfl⟩ := h
  cases p with
  | nil => simp [span] at hs; omega
  | cons w p =>
    refine ⟨plug p y, by simp [plug], ?_⟩
    rw [span] at hs
    rw [plug, order_link]
    omega

theorem at_link (w y : RTree) : Present (link w y) w.order :=
  ⟨[w], y, by simp [span], rfl⟩

theorem link_identify (hw : w.order ≤ y.order) :
    route (link w y) w.order = [w] ∧ lower (link w y) w.order = y :=
  identify (by rw [order_link]; omega) (by simp [span]) rfl

theorem upper_first (hw : w.order ≤ y.order) : upper (link w y) w.order = w := by
  rw [upper, (link_identify hw).1]
  simp [upperPath]

theorem lift_position (w : RTree) (h : Present y d) : Present (link w y) (w.order + d) :=
  ⟨w :: route y d, lower y d, by rw [span, h.spec.1], by rw [plug, h.spec.2]⟩

theorem descend_position (h : Present (link w y) j) (hj : 0 < j)
    (hb : 2*j ≤ (link w y).order) (hw : w.order ≤ y.order) :
    w.order ≤ j ∧ Present y (j - w.order) := by
  obtain ⟨p, z, hs, he⟩ := h
  cases p with
  | nil => simp [span] at hs; omega
  | cons u p =>
    rw [span] at hs
    rw [plug] at he
    rw [order_link] at hb
    have h' := congrArg order he
    rw [order_link, order_link, order_plug] at h'
    obtain ⟨hz, rfl⟩ := large_link_eq he (by rw [order_link, order_plug]; omega)
    exact ⟨by omega, p, z, by omega, hz⟩

theorem shift_present (hb : 2*(w.order+d) ≤ (link w y).order) :
    Present (link w y) (w.order+d) ↔ Present y d := by
  refine ⟨fun h => ?_, lift_position _⟩
  have hw := w.order_pos
  have hh := descend_position h (by omega) hb (by rw [order_link] at hb; omega)
  rw [Nat.add_sub_cancel_left] at hh
  exact hh.2

theorem shift_identify (hb : 2*(w.order+d) ≤ (link w y).order) (h : Present y d) :
    route (link w y) (w.order+d) = w :: route y d ∧
      lower (link w y) (w.order+d) = lower y d :=
  identify hb (by rw [span, h.spec.1]) (by rw [plug, h.spec.2])

theorem upper_shift (hb : 2*(w.order+d) ≤ (link w y).order)
    (hd : 0 < d) (h : Present y d) :
    upper (link w y) (w.order+d) = link w (upper y d) := by
  rw [upper, (shift_identify hb h).1, upperPath, ite_eq_right (h.nonempty hd)]
  rfl

end StanleyM3.Path
