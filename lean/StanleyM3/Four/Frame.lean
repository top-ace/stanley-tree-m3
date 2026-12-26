module
public import StanleyM3.Three.TermProducts

/-! The short interval for four branches. Only completions strictly
before the initial position k are used at the current record.
At the proposed new mark r, keep all marks above a−r free as well.
Only the new mark can occur twice in a single factor. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Four
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint StanleyM3.Three

variable {a s c k i j n d b r z t e w : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a 4 s c k l h u v} {P : Record q} {strong : Bool}
variable {A B F G : R} {N : ℕ → R}

/-- The short weight estimate of Section 7. -/
theorem short (tr : Trail q strong P) (hd : P.disjoint) :
    4*P.b+s+1+k ≤ a+4*(P.d-2) := by
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨w,f,hr⟩ := Record.row tr hd hx
  have := hr.lower_weight
  have := hr.upper
  have := P.half
  have := P.lower
  by_contra! ha
  let i := 4*P.b+s+1-w
  have hi : a-k < i := by unfold i; omega
  exact hr.forbidden (i := i) (by omega) (by unfold i; omega) (by unfold i; omega)

def marks (a r : ℕ) := insert r (Icc (a-r+1) a)

structure Scene (P : Record q) (strong : Bool) (e r z : ℕ) : Prop where
  trail : Trail q strong P
  sep : P.disjoint
  next : P.Next e
  space : 4*P.b+s+1+k ≤ a+4*(P.d-2)
  newSize : r = a-(P.b+e)
  oldSize : z = a-P.b
  repeated : 2*r ≤ a

namespace Scene
variable (H : Scene P strong e r z)
include H

theorem later : P.d < k ∧ k + P.d ≤ P.b := by
  refine H.trail.segment.resolve_left ?_
  intro hh
  have := q.narrow
  have := H.trail.geo_lt
  have := H.next.bounded
  have := H.newSize
  have := H.repeated
  omega

theorem limits :
    5*k < a ∧ e+2 ≤ P.d ∧ s < k ∧ 2*P.b+k < a ∧ k < r := by
  have := H.later
  have := H.space
  have := H.newSize
  have := H.next.bounded
  have := P.geo_le
  have := H.repeated
  omega

theorem room : LocalBudget a P.b e := by
  have := H.limits
  have := H.later
  have := H.next.pos
  constructor <;> omega

theorem band : Three.Band a r z (marks a r) := by
  have := H.newSize
  have := H.oldSize
  have := H.room.outer
  have := H.room.third
  have := H.next.pos
  have := P.b_pos
  refine ⟨?_,?_,?_,?_,?_,by simp [marks],?_,?_⟩
  all_goals try omega
  · exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩)
  intro i hi
  rcases mem_insert.mp hi with h|h
  · omega
  have := mem_Icc.mp h
  have := H.repeated
  omega

theorem prev_lt : z < a := by have := H.oldSize; have := P.b_pos; have := P.half; omega

theorem top : a ∈ marks a r := by
  have := H.band.big
  have := H.repeated
  exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega,le_rfl⟩)

theorem small : s < r := by have := H.limits; omega

theorem prev (hx : x ∈ l+h) : deriv z x = P.slope x := by
  rw [H.oldSize,Record.slope,markAt,E_eq (q.maximal _ hx)];rfl

theorem subsequent (hx : x ∈ l+h) : deriv r x = P.B e x := by
  rw [H.newSize,Record.B,markAt,E_eq (q.maximal _ hx)];rfl

/-- The new types are either disjoint or matched without repeats.
The input to the contact calculation is the local short estimate. -/
theorem alternative :
    (∀ x ∈ l, ∀ y ∈ h, P.new e x ≠ P.new e y) ∨
      (l.map (P.new e) = h.map (P.new e) ∧ (l.map (P.new e)).Nodup) := by
  by_cases he : ∀ x ∈ l, ∀ y ∈ h, P.new e x ≠ P.new e y
  · exact .inl he
  push Not at he
  obtain ⟨x,hx,y,hy,hxy⟩ := he
  have n := H.next
  have hb := H.room
  have tr := H.trail
  have faces : Faces (P.out e 1 X) (P.dataAt e) (P.label e) l h := by
    intro b hb' c hc'
    by_cases hw : P.label e c = P.label e b
    · obtain ⟨_,ht⟩ := cross_contact tr H.sep hb' hc'
      exact n.same_order tr hb ht hw
    exact n.project_off_order 1 tr hb (by simp [hb']) (by simp [hc']) hw
  have rows : ∃ w, HighCol.Rows (P.dataAt e) l h w ∧ HighCol.Rows (P.dataAt e) h l w := by
    apply cross_rows q.toPair
    intro b hb' c hc'
    by_cases hw : P.label e c = P.label e b
    · obtain ⟨_,ht⟩ := cross_contact tr H.sep hb' hc'
      obtain ⟨ho,hn⟩ := ht.data_order tr hb n.pos n.bounded (curve_inj hw)
      exact ⟨hn,ht.pos.trans_eq ho.symm⟩
    exact (faces _ hb' _ hc').positive (sub_ne_zero.mpr hw)
  obtain ⟨_,h₁,h₂⟩ := rows
  have hh := n.label_iff tr hb.outer (show y ∈ l+h by simp [hy]) (show x ∈ l+h by simp [hx])
  have hm := faces.matching h₁ h₂ hx hy (hh.mpr hxy) (n.label_varies tr hb.outer)
  exact .inr (transfer_match (fun _ hu _ hv => n.label_iff tr hb.outer hv hu) hm.1 hm.2)

end Scene
end StanleyM3.Four
