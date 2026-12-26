module
public import StanleyM3.Disjoint.Records

/-! Moving a record from the local descendant back to the original path.
Until the half-order bound is reestablished, only local routes are used. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial RTree M3 StanleyM3.Path
open scoped Classical

variable {a m s c k b i j e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

theorem local_present (hx : Present x b) (hb : b+(b+j) ≤ x.order) :
    Present (Path.lower x b) j ↔ Present x (b+j) := by
  constructor
  · intro h
    have he := prefix_present hx h.spec.2.symm
    rwa [h.spec.1] at he
  intro h
  obtain ⟨p,_,he,hp⟩ := nested_positions hx h (by omega) hb
  exact ⟨p,Path.lower x (b+j),by omega,he.symm⟩

theorem local_route (hx : Present x b) (hj : Present (Path.lower x b) j)
    (hb : 2*(b+j) ≤ x.order) :
    route x (b+j) = route x b ++ route (Path.lower x b) j ∧
    Path.lower x (b+j) = Path.lower (Path.lower x b) j := by
  exact identify hb (by rw [span_append,hx.spec.1,hj.spec.1])
    (by rw [plug_append,hj.spec.2,hx.spec.2])

theorem local_cut (hx : Present x b) (hc : Consecutive (Path.lower x b) i j)
    (hb : b+(b+j) ≤ x.order) : Consecutive x (b+i) (b+j) := by
  obtain ⟨hi,hj,hij,hn⟩ := hc
  refine ⟨(local_present hx (by omega)).mp hi,(local_present hx hb).mp hj,by omega,?_⟩
  intro t ht ht' hp
  exact hn (t-b) (by omega) (by omega) ((local_present hx (by omega)).mpr (by rwa
    [Nat.add_sub_of_le (by omega : b ≤ t)]))

theorem Record.ordered (hr : r.b < t.b) : t.d ≤ t.b-r.b := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  have ht := t.cut _ hx'
  have := t.size
  by_contra! he
  exact ht.2.2.2 r.b (by omega) hr (r.present hx')

namespace Record.Next
variable (n : r.Next e)
include n

theorem through (hx : x ∈ l+h) (hy : y ∈ l+h) :
    SameThrough (Path.lower x r.b) (Path.lower y r.b) (e-1) := by
  apply (sameThrough_iff ((r.lower_order hx).trans (r.lower_order hy).symm)).mpr
  exact fun j hj _ => n.before _ (by have := n.pos; omega) _ hx _ hy

theorem actual (hb : r.b+(r.b+e) ≤ a) (hx : x ∈ l+h) :
    Present (Path.lower x r.b) e := by
  by_contra hn
  have absent (y : RTree) (hy : y ∈ l+h) : ¬Present (Path.lower y r.b) e := by
    intro h
    have he := (local_present (r.present hy) (by rw [q.maximal _ hy]; exact hb)).mp h
    have hh := n.inner
    have h₀ : 0 < r.b+e := by have := n.pos; omega
    have hy' := (present_iff h₀).mp he
    rw [q.maximal _ hy] at hy'
    have hp : 0 < number x (x.order-(r.b+e)) := by
      rw [q.maximal _ hx]
      exact hy'.trans_eq (q.table (a-(r.b+e)) (by omega) (by omega) _ hy _ hx)
    exact hn ((local_present (r.present hx) (by rw [q.maximal _ hx]; exact hb)).mpr
      ((present_iff h₀).mpr hp))
  exact n.vary fun y hy z hz => by simp [Path.code,absent y hy,absent z hz]

theorem last (hb : r.b+(r.b+e) ≤ a) :
    ∃ i, i < e ∧ ∀ x ∈ l+h, Consecutive (Path.lower x r.b) i e := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  obtain ⟨i,hi⟩ := previous (n.actual hb hx') n.pos
  have he := hi.2.2.1
  refine ⟨i,he,fun y hy => ⟨((n.through hx' hy).present i (by omega)).mp hi.1,
    n.actual hb hy,he,?_⟩⟩
  exact fun j hj hj' h => hi.2.2.2 j hj hj' (((n.through hx' hy).present j (by omega)).mpr h)

end Record.Next

namespace Record.Next
variable (n : r.Next e)
include n

theorem new_eq (hb : 2*(r.b+e) < a) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    lastSeg (r.b+e) x = lastSeg (r.b+e) y ↔ r.new e x = r.new e y := by
  obtain ⟨i,hi,hc⟩ := n.last (by omega)
  have hh (z) (hz : z ∈ l+h) :
      r.new e z = Path.plug (route (Path.lower z r.b) i) (lastSeg (r.b+e) z) := by
    have ho := q.maximal _ hz
    have hr := (local_route (r.present hz) (hc _ hz).2.1 (by omega)).1
    have he := lastSeg_eq (hc _ hz) (by rw [r.lower_order hz]; omega)
    rw [Record.new,he.2.2.2,show lastSeg (r.b+e) z = (route z (r.b+e)).getLastD z from rfl,hr,he.1,← List.append_assoc,List.getLastD_concat]
  rw [hh x hx,hh y hy,(n.through hx hy).route_eq (by omega : i ≤ e-1)
    (by rw [r.lower_order hx]; omega)]
  exact (plug_injective _).eq_iff.symm

theorem extend (hb : 2*(r.b+e)<a) :
    ∃ t : Record q, t.b = r.b+e ∧ t.d ≤ e ∧
      ∀ x ∈ l+h, ∀ y ∈ l+h, t.seg x = t.seg y ↔ r.new e x = r.new e y := by
  obtain ⟨i,hi,hc⟩ := n.last (by omega)
  have hv : ¬Common (l+h) (lastSeg (r.b+e)) := by
    intro he
    apply n.vary
    intro x hx y hy
    have hp := n.actual (by omega) hx
    have hp' := n.actual (by omega) hy
    exact code_eq_iff.mpr ⟨iff_of_true hp hp',fun _ => (n.new_eq hb hx hy).mp (he _ hx _ hy)⟩
  have hc' (x) (hx : x ∈ l+h) : Consecutive x (r.b+i) (r.b+e) :=
    local_cut (r.present hx) (hc _ hx) (by rw [q.maximal _ hx]; omega)
  obtain ⟨t,ht,hd⟩ := exists_record q (r.lower.trans (Nat.le_add_right _ _)) hb
    (by omega : r.b+i < r.b+e) hc' hv
  refine ⟨t,ht,by omega,fun x hx y hy => ?_⟩
  rw [Record.seg,ht]
  exact n.new_eq hb hx hy

theorem trail (old : Trail q strong r) (ht : t.b = r.b+e)
    (hs : strong = true → e ≤ r.raw) : Trail q strong t := by
  have he : t.b-r.b = e := by omega
  exact .step old (by rw [he]; exact n) (by rw [he]; exact hs)

end Record.Next

namespace Trail
variable (tr : Trail q strong r)
include tr

theorem small : r.d ≤ k := by
  induction tr with
  | initial r he => exact r.size.trans_eq he
  | @step r t old adj hs ih =>
    have ht : r.b < t.b := by have := adj.pos; omega
    exact (Record.ordered ht).trans (adj.bounded.trans (r.geo_lt.le.trans ih))

theorem segment : r.b = k ∨ (r.d < k ∧ k + r.d ≤ r.b) := by
  induction tr with
  | initial r he => exact .inl he
  | @step r t old adj hs _ =>
    have ht : r.b < t.b := by have := adj.pos; omega
    have := Record.ordered ht
    have := adj.bounded
    have := r.geo_lt
    have := old.small
    have := r.lower
    exact .inr (by omega)

theorem geo_lt : r.geo < k := r.geo_lt.trans_le tr.small

end Trail


end StanleyM3.Disjoint
