module
public import StanleyM3.Path.Counts

/-! Counting ordered choices of two cuts. Nested pairs are counted once
for each occurrence of the outer subtree and each occurrence within it. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree Centroid

variable {x y : RTree} {s t : Multiset RTree} {v w : ℕ}

def pairsIn (s : Multiset RTree) (v w : ℕ) : ℕ :=
  (s.map fun x => if v = x.order then number x w else 0).sum

def nested (x : RTree) (v w : ℕ) : ℕ := pairsIn (descendants x) v w

theorem pairs_add (s t : Multiset RTree) (v w : ℕ) :
    pairsIn (s + t) v w = pairsIn s v w + pairsIn t v w := by
  simp [pairsIn]

theorem pairs_below (x : RTree) (v w : ℕ) :
    pairsIn (below x) v w = (if v = x.order then number x w else 0) + nested x v w := by
  simp [pairsIn, below, nested]

theorem nested_zero_outer (h : x.order ≤ v) : nested x v w = 0 := by
  apply Multiset.sum_eq_zero
  intro a ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha
  have := descendant_lt hy
  exact ite_eq_right (by omega)

theorem nested_zero_inner (h : v ≤ w) : nested x v w = 0 := by
  apply Multiset.sum_eq_zero
  intro a ha
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp ha
  split
  · next h' => exact number_eq_zero (h' ▸ h)
  · rfl

theorem nested_pos : 0 < nested x v w ↔
    ∃ y ∈ descendants x, y.order = v ∧ ∃ z ∈ descendants y, z.order = w := by
  constructor
  · contrapose!
    intro h
    apply Nat.le_zero.mpr
    apply Multiset.sum_eq_zero
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha
    split
    · next he =>
      by_contra! hn
      obtain ⟨z, hz, hw⟩ := number_pos.mp (Nat.pos_of_ne_zero hn)
      exact h y hy he.symm z hz hw
    · rfl
  rintro ⟨y, hy, rfl, hz⟩
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hy
  rw [nested, pairsIn, hs, Multiset.map_cons, Multiset.sum_cons, ite_eq_left rfl]
  exact Nat.add_pos_left (number_pos.mpr hz) _

/-- A mixed second derivative counts ordered choices. The diagonal removes
the impossible choice of the same edge twice. -/
def tally (s : Multiset RTree) (v w : ℕ) : ℚ :=
  (countOrder s v : ℚ) * countOrder s w -
  (if v = w then (countOrder s v : ℚ) else 0) -
  pairsIn s v w - pairsIn s w v +
  pairsIn s (v + w) v + pairsIn s (v + w) w

theorem tally_add (s t : Multiset RTree) (v w : ℕ) :
    tally (s + t) v w = tally s v w + tally t v w +
      (countOrder s v : ℚ) * countOrder t w + (countOrder s w : ℚ) * countOrder t v := by
  simp only [tally, count_add, pairs_add, Nat.cast_add]
  split <;> ring

theorem tally_below (x : RTree) (v w : ℕ) :
    tally (below x) v w = tally (descendants x) v w +
      if v + w = x.order then (number x v : ℚ) + number x w else 0 := by
  simp only [tally, count_below, pairs_below, Nat.cast_add]
  change ((number x v : ℚ) + _) * ((number x w : ℚ) + _) - _ - _ - _ + _ + _ =
    (number x v : ℚ) * number x w - (if v = w then (number x v : ℚ) else 0) -
    nested x v w - nested x w v + nested x (v+w) v + nested x (v+w) w + _
  split_ifs <;> first | omega | (simp only [Nat.cast_one, Nat.cast_zero]; ring)

end StanleyM3.Path
