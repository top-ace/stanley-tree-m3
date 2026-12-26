module
public import StanleyM3.Centroid.Descendants

/-! At every strict ancestor of a chosen descendant remove the path child.
The resulting rooted trees, in order from the root, encode the whole path.
Each step retains its off-path children as an unordered multiset. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree Centroid
open scoped Classical

variable {x y z w u : RTree} {p q r : List RTree} {i j k d : ℕ}

/-- Restore a path child at the root of a segment. -/
def link (w y : RTree) : RTree := node (y ::ₘ w.children)

@[simp] theorem children_link (w y : RTree) :
    (link w y).children = y ::ₘ w.children := by simp [link]

theorem order_children (w : RTree) : total w.children + 1 = w.order := by
  simpa only [node_children] using (order_node w.children).symm

@[simp] theorem order_link (w y : RTree) :
    (link w y).order = w.order + y.order := by
  have := order_children w
  rw [link, order_node, total_cons]
  omega

theorem P_link (w y : RTree) : (link w y).P = w.P * y.Q := by
  rw [link, P_node, forest_cons, mul_comm]
  rfl

theorem link_injective (w : RTree) : Function.Injective (link w) := by
  intro y z h
  have he := congrArg children h
  rwa [children_link, children_link, Multiset.cons_inj_left] at he

theorem frame_injective (y : RTree) : Function.Injective fun w => link w y := by
  intro w u h
  change link w y = link u y at h
  have he := congrArg children h
  rw [children_link, children_link, Multiset.cons_inj_right] at he
  simpa only [node_children] using congrArg node he

theorem link_of_child (hy : y ∈ x.children) : ∃ w, x = link w y := by
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hy
  exact ⟨node s, by rw [link, children_node, ← hs, node_children]⟩

theorem large_link_eq (he : link w y = link u z)
    (h : (link w y).order ≤ y.order + z.order) : y = z ∧ w = u := by
  have hm : z ∈ (link w y).children := by rw [he, children_link]; simp
  rw [children_link, Multiset.mem_cons] at hm
  have he' : y = z := by
    rcases hm with h' | h'
    · exact h'.symm
    have := child_lt h'
    rw [order_link] at h
    omega
  subst z
  exact ⟨rfl, frame_injective y he⟩

/-- The sum of the segment orders is the position of the lower tree. -/
def span : List RTree → ℕ
  | [] => 0
  | w :: p => w.order + span p

/-- Rebuild from the bottom up, retaining the lower tree. -/
def plug : List RTree → RTree → RTree
  | [], y => y
  | w :: p, y => link w (plug p y)

/-- The rooted tree above the last edge. Only nonempty paths are used. -/
def upperPath : List RTree → RTree
  | [] => node 0
  | w :: p => if p = [] then w else link w (upperPath p)

theorem span_append (p q : List RTree) : span (p ++ q) = span p + span q := by
  induction p with
  | nil => simp [span]
  | cons w p ih => simp [span, ih, add_assoc]

theorem zero_iff (p : List RTree) : span p = 0 ↔ p = [] := by
  cases p with
  | nil => simp [span]
  | cons w p => simp [span, Nat.ne_of_gt w.order_pos]

theorem span_pos (h : p ≠ []) : 0 < span p :=
  Nat.pos_of_ne_zero (mt (zero_iff p).mp h)

theorem plug_append (p q : List RTree) (x : RTree) :
    plug (p ++ q) x = plug p (plug q x) := by
  induction p <;> simp [plug, *]

theorem plug_injective (p : List RTree) : Function.Injective (plug p) := by
  induction p with
  | nil => exact Function.injective_id
  | cons w p ih => exact (link_injective w).comp ih

theorem order_plug (p : List RTree) (x : RTree) :
    (plug p x).order = span p + x.order := by
  induction p <;> simp [plug, span, *, add_assoc]

theorem upper_snoc (p : List RTree) (w : RTree) :
    upperPath (p ++ [w]) = plug p w := by
  induction p <;> simp [upperPath, plug, *]

theorem order_upper (hp : p ≠ []) : (upperPath p).order = span p := by
  induction p with
  | nil => contradiction
  | cons w p ih =>
    rw [upperPath, span]
    split
    · next h => simp [h, span]
    · next h => rw [order_link, ih h]

theorem plugged_descendant (hp : p ≠ []) (y : RTree) : y ∈ descendants (plug p y) := by
  induction p with
  | nil => contradiction
  | cons w p ih =>
    have hc : plug p y ∈ (plug (w :: p) y).children := by simp [plug]
    by_cases h : p = []
    · subst p
      exact child_mem hc
    exact below_child hc (ih h)

theorem of_descendant (hy : y ∈ descendants x) :
    ∃ p, p ≠ [] ∧ plug p y = x := by
  induction x using RTree.induction with
  | h s ih =>
    rw [descendants_node, Multiset.mem_add] at hy
    rcases hy with h | h
    · obtain ⟨w, he⟩ := link_of_child (show y ∈ (node s).children by simpa)
      exact ⟨[w], List.cons_ne_nil _ _, he.symm⟩
    obtain ⟨z, hz, h⟩ := Multiset.mem_bind.mp h
    obtain ⟨p, _, hp⟩ := ih z hz h
    obtain ⟨w, he⟩ := link_of_child (show z ∈ (node s).children by simpa)
    exact ⟨w :: p, List.cons_ne_nil _ _, by rw [plug, hp, ← he]⟩

/-- If the two lower trees do not fit side by side, the longer path is
an extension of the shorter one. This statement preserves the attachment sites. -/
theorem chain (he : plug p y = plug q z)
    (hl : (plug p y).order ≤ y.order + z.order) (hy : z.order ≤ y.order) :
    ∃ r, q = p ++ r ∧ y = plug r z := by
  induction p generalizing q with
  | nil => exact ⟨q, rfl, he⟩
  | cons w p ih =>
    cases q with
    | nil =>
      have hh := congrArg order he
      rw [order_plug, span, plug] at hh
      have := w.order_pos
      omega
    | cons u q =>
      rw [plug, plug] at he
      rw [plug] at hl
      have h1 := order_plug p y
      have h2 := order_plug q z
      obtain ⟨h, rfl⟩ := large_link_eq he (by omega)
      rw [order_link] at hl
      obtain ⟨r, rfl, hr⟩ := ih h (by omega)
      exact ⟨r, rfl, hr⟩

theorem same_position (he : plug p y = plug q z)
    (hl : (plug p y).order ≤ 2 * y.order) (hs : span p = span q) :
    p = q ∧ y = z := by
  have hh := congrArg order he
  rw [order_plug, order_plug] at hh
  obtain ⟨r, rfl, hr⟩ := chain he (by omega) (by omega)
  rw [span_append] at hs
  have hr' := (zero_iff r).mp (by omega)
  subst r
  exact ⟨(List.append_nil p).symm, hr⟩

end StanleyM3.Path
