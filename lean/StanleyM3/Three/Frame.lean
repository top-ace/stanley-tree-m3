module
public import StanleyM3.Three.OnCase

/-! An adjacent pair of marks, described by their sizes z and r.
The new position may have reached or crossed the half-order cutoff. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset

structure Frame (P : Record q) (e r z : ℕ) : Prop where
  trail : Trail q true P
  disjoint : P.disjoint
  next : P.Next e
  newSize : r = a-(P.b+e)
  oldSize : z = a-P.b

namespace Frame
variable (H : Frame P e r z)
include H

theorem room : LocalBudget a P.b e :=
  local_budget H.trail H.disjoint H.next.pos H.next.bounded

theorem band : Band a r z (Icc r a) := by
  have := H.newSize
  have := H.oldSize
  have := H.room.outer
  have := H.room.third
  have := H.next.pos
  have := P.b_pos
  refine ⟨?_,?_,?_,?_,?_,mem_Icc.mpr ?_,mem_Icc.mpr ?_,fun _ hi => mem_Icc.mp hi⟩ <;> omega

theorem prev_lt : z < a := by have := H.oldSize; have := P.b_pos; have := P.half; omega
theorem new_lt : r < a := H.band.ordered.trans H.prev_lt
theorem offset : r + e = z := by have := H.oldSize; have := H.newSize; have := H.room.outer; omega
theorem twice : z < 2*r := by have := H.offset; have := H.oldSize; have := H.room.inner; omega

theorem late (hh : k < P.b) : s < r := by
  have := budget H.trail H.disjoint
  have := H.trail.segment
  have := H.next.bounded
  have := P.geo_lt
  have := H.newSize
  omega

theorem small (he : u ≠ v) : s < z ∧ s < 2*r := by
  suffices s < z from ⟨this,this.trans H.twice⟩
  rcases P.lower.eq_or_lt with h|h
  · rw [H.oldSize,← h]
    exact q.below he
  exact (H.late h).trans H.band.ordered

theorem first_equal (hb : P.b = k) (hr : 2*r ≤ a) : u = v := by
  by_contra he
  have := (q.room q.failure.prefix).1
  have := (q.gap_small he).1
  have := q.below he
  have := H.next.bounded
  have := H.trail.geo_lt
  have := H.newSize
  omega

theorem top : a ∈ Icc r a := mem_Icc.mpr ⟨H.new_lt.le,le_rfl⟩

theorem prev (hx : x ∈ l+h) : deriv z x = P.slope x := by
  rw [H.oldSize,Record.slope,markAt,E_eq (q.maximal _ hx)];rfl

theorem subsequent (hx : x ∈ l+h) : deriv r x = P.B e x := by
  rw [H.newSize,Record.B,markAt,E_eq (q.maximal _ hx)];rfl

end Frame

end StanleyM3.Three

