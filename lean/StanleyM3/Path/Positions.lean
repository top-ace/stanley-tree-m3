module
public import StanleyM3.Path.Counts
public import StanleyM3.Path.Frames

/-! Actual positions, including position zero. The uniqueness and nesting
arguments require only that the lower orders add up to at least the ambient order. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree Centroid
open scoped Classical

variable {x y z w : RTree} {p q : List RTree} {i j k d : ℕ}

def Present (x : RTree) (j : ℕ) : Prop :=
  ∃ p : List RTree, ∃ y : RTree, span p = j ∧ plug p y = x

def route (x : RTree) (j : ℕ) : List RTree :=
  if h : Present x j then h.choose else []

def lower (x : RTree) (j : ℕ) : RTree :=
  if h : Present x j then h.choose_spec.choose else x

def upper (x : RTree) (j : ℕ) : RTree := upperPath (route x j)

theorem Present.spec (h : Present x j) : span (route x j) = j ∧ plug (route x j) (lower x j) = x := by
  rw [route, lower, dite_eq_left h, dite_eq_left h]
  exact h.choose_spec.choose_spec

theorem Present.add_order (h : Present x j) : j + (lower x j).order = x.order := by
  have e := congrArg order h.spec.2
  rwa [order_plug, h.spec.1] at e

theorem Present.lt_order (h : Present x j) : j < x.order :=
  (Nat.lt_add_of_pos_right (lower x j).order_pos).trans_eq h.add_order

theorem Present.nonempty (h : Present x j) (hj : 0 < j) : route x j ≠ [] :=
  mt (zero_iff _).mpr (h.spec.1.trans_ne hj.ne')

theorem Present.upper_order (h : Present x j) (hj : 0 < j) : (upper x j).order = j :=
  (order_upper (h.nonempty hj)).trans h.spec.1

theorem Present.lower_mem (h : Present x j) (hj : 0 < j) :
    lower x j ∈ descendants x := by
  have hm := plugged_descendant (h.nonempty hj) (lower x j)
  rwa [h.spec.2] at hm

theorem present_zero (x : RTree) : Present x 0 := ⟨[], x, rfl, rfl⟩

@[simp] theorem route_zero (x : RTree) : route x 0 = [] :=
  (zero_iff _).mp (present_zero x).spec.1

@[simp] theorem lower_zero (x : RTree) : lower x 0 = x := by
  have h := (present_zero x).spec.2
  rwa [route_zero, plug] at h

theorem present_iff (hj : 0 < j) : Present x j ↔ 0 < number x (x.order - j) := by
  constructor
  · intro h
    have := h.add_order
    exact number_pos.mpr ⟨_, h.lower_mem hj, by omega⟩
  intro hn
  obtain ⟨y, hy, ho⟩ := number_pos.mp hn
  obtain ⟨p, _, hp⟩ := of_descendant hy
  have hh := congrArg order hp
  rw [order_plug] at hh
  have := y.order_pos
  exact ⟨p, y, by omega, hp⟩

theorem indicator (x : RTree) (hj : 0 < j) (hb : 2 * j ≤ x.order) :
    number x (x.order - j) = if Present x j then 1 else 0 := by
  have := at_most_one (x := x) (j := x.order - j) (by omega)
  split
  · next h =>
    have hp := (present_iff hj).mp h
    omega
  · next h =>
    have hp := mt (present_iff hj).mpr h
    omega

theorem identify (hb : 2 * j ≤ x.order) (hs : span p = j) (he : plug p y = x) :
    route x j = p ∧ lower x j = y := by
  have h : Present x j := ⟨p, y, hs, he⟩
  have hl : (plug (route x j) (lower x j)).order ≤ 2 * (lower x j).order := by
    rw [h.spec.2]
    have := h.add_order
    omega
  exact same_position (h.spec.2.trans he.symm) hl (h.spec.1.trans hs.symm)

theorem nested_positions (hi : Present x i) (hj : Present x j)
    (hij : i ≤ j) (hb : i + j ≤ x.order) :
    ∃ r, route x j = route x i ++ r ∧ lower x i = plug r (lower x j) ∧ span r = j - i := by
  have hi' := hi.add_order
  have hj' := hj.add_order
  obtain ⟨r, hr, hl⟩ := chain (hi.spec.2.trans hj.spec.2.symm)
    (by rw [hi.spec.2]; omega) (by omega)
  have h := hj.spec.1
  rw [hr, span_append, hi.spec.1] at h
  exact ⟨r, hr, hl, by omega⟩

theorem ordered_descendant (hi : Present x i) (hj : Present x j)
    (hij : i < j) (hb : i + j ≤ x.order) :
    lower x j ∈ descendants (lower x i) := by
  obtain ⟨r, _, hl, hr⟩ := nested_positions hi hj hij.le hb
  rw [hl]
  exact plugged_descendant (mt (zero_iff _).mpr (by omega)) _

def Consecutive (x : RTree) (i j : ℕ) : Prop :=
  Present x i ∧ Present x j ∧ i < j ∧ ∀ d, i < d → d < j → ¬ Present x d

theorem prefix_present (hp : Present x i) (he : lower x i = plug q y) :
    Present x (i + span q) :=
  ⟨route x i ++ q, y, by rw [span_append, hp.spec.1], by rw [plug_append, ← he, hp.spec.2]⟩

theorem segment (h : Consecutive x i j) (hb : i + j ≤ x.order) :
    ∃ w, route x j = route x i ++ [w] ∧ lower x i = link w (lower x j) ∧
      w.order = j - i ∧ upper x j = plug (route x i) w := by
  obtain ⟨hi, hj, hij, hnone⟩ := h
  obtain ⟨r, hr, hl, hs⟩ := nested_positions hi hj hij.le hb
  cases r with
  | nil => rw [span] at hs; omega
  | cons w r =>
    rw [span] at hs
    have h0 : r = [] := by
      by_contra hn
      have hr' := span_pos hn
      have hw := w.order_pos
      have hh : lower x i = plug [w] (plug r (lower x j)) := hl
      have hp := prefix_present hi hh
      rw [span, span, add_zero] at hp
      exact hnone _ (by omega) (by omega) hp
    subst r
    rw [span, add_zero] at hs
    exact ⟨w, hr, hl, hs, by rw [upper, hr, upper_snoc]⟩

theorem consecutive_child (h : Consecutive x i j) (hb : i + j ≤ x.order) :
    lower x j ∈ (lower x i).children := by
  obtain ⟨w, _, he, _⟩ := segment h hb
  rw [he, children_link]
  exact Multiset.mem_cons_self ..

/-- The common positions corollary, stated for a pair of columns.
The single-edge table is the only comparison input. -/
theorem positions (ho : x.order = y.order)
    (hn : ∀ k, 0 < k → k < x.order → number x k = number y k) :
    (∀ j, 2 * j < x.order → (Present x j ↔ Present y j)) ∧
    (∀ j, 0 < j → 2 * j < x.order →
      number x (x.order - j) = if Present x j then 1 else 0) ∧
    (∀ i j, Present x i → Present x j → i < j → 2 * j < x.order →
      lower x j ∈ descendants (lower x i)) ∧
    (∀ i j, Consecutive x i j → 2 * j < x.order → lower x j ∈ (lower x i).children) ∧
    (∀ k, 0 < k → k < x.order →
      (layer x.P k).coeff (Finsupp.single k 1) = (layer y.P k).coeff (Finsupp.single k 1)) := by
  refine ⟨?_, fun _ hp hb => indicator x hp hb.le,
    fun _ _ hi hj hij hb => ordered_descendant hi hj hij (by omega),
    fun _ _ h hb => consecutive_child h (by have := h.2.2.1; omega),
    fun k hk hk' => common_layer_number (hn k hk hk')⟩
  intro j hb
  by_cases h0 : j = 0
  · subst j
    exact iff_of_true (present_zero _) (present_zero _)
  have hp := Nat.pos_of_ne_zero h0
  rw [present_iff hp, present_iff hp, hn _ (by omega) (by omega), ho]

end StanleyM3.Path
