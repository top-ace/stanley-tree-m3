module
public import StanleyM3.Three.OlderMarks

/-! First old contact of a pair. Equal current segments preserve its
precision, whereas unequal segments differ strictly before d. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


theorem first_old (tr : Trail q true p) (hb : k < p.b) : Old p k := by
  induction tr with
  | initial p he => omega
  | @step p z old adj hs ih =>
    have w : Step p z := ⟨old,adj,hs rfl⟩
    rcases p.lower.eq_or_lt with e|e
    · exact Eq.mp (congrArg (Old z) e.symm) w.before
    exact w.earlier (ih e)

def contact (p : Record q) (x y : RTree) :=
  Nat.findGreatest (OldAgree p x y) k

theorem contact_le (p : Record q) (x y : RTree) : contact p x y ≤ k := Nat.findGreatest_le _

theorem contact_spec (p : Record q) (x y : RTree) : OldAgree p x y (contact p x y) :=
  Nat.findGreatest_spec (Nat.zero_le k)
    (show OldAgree p x y 0 from fun _ _ _ hi => by omega)

theorem contact_ge (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    p.d ≤ contact p x y :=
  Nat.le_findGreatest tr.small (fun _ hi => hi.2 x hx y hy)

theorem contact_lt (tr : Trail q true p) (hb : k < p.b) (hx : x ∈ l) (hy : y ∈ h) :
    contact p x y < k := by
  obtain ⟨r,hr,hd⟩ := q.initial
  apply lt_of_le_of_ne (contact_le p x y)
  intro he
  have hh := contact_spec p x y k (first_old tr hb)
  rw [he,← hr] at hh
  have hu := segment_test (.initial r hr) (Multiset.mem_add.mpr (.inl hx))
    (Multiset.mem_add.mpr (.inr hy)) hh
  exact hd _ hx _ hy (P_injective (hu.eq_of_bound
    ((r.seg x).P_degree.trans_le ((r.order (by simp [hx])).trans_le r.size))
    ((r.seg y).P_degree.trans_le ((r.order (by simp [hy])).trans_le r.size))))

theorem contact_witness (tr : Trail q true p) (hb : k < p.b) (hx : x ∈ l) (hy : y ∈ h) :
    ∃ i, Old p i ∧ ¬ Agree (contact p x y+1) (markRow i x) (markRow i y) := by
  by_contra! hn
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (contact_lt tr hb hx hy)
    (show OldAgree p x y (contact p x y+1) from hn))

theorem parallel_return (p : Record q) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : n ≤ k) (hp : Parallel n (route x p.b) (route y p.b))
    (ha : p.b+(p.b+e) < a)
    (he : E (bottom p.b x) e = E (bottom p.b y) e) :
    Agree n (markRow (p.b+e) x) (markRow (p.b+e) y) := by
  have ho (z) (hz : z ∈ l+h) : (bottom p.b z).order = a-p.b := p.lower_order hz
  rw [E_eq (ho _ hx),E_eq (ho _ hy),Nat.sub_sub] at he
  have h₀ : n ≤ (bottom p.b x).order := by rw [ho _ hx]; have := p.lower;omega
  have hh := (hp.up ((ho _ hx).trans (ho _ hy).symm) (i := a-(p.b+e))
    (by rw [(p.present hx).spec.1];omega) (by rw [ho _ hx];omega) h₀
    (parallel_bottom p hx hy hn hp) (by rw [he]; exact Agree.refl _ _)).2
  rw [bottom,bottom,(p.present hx).spec.2,(p.present hy).spec.2] at hh
  rw [markRow,markRow,E_eq (q.maximal _ hx),E_eq (q.maximal _ hy)]
  exact hh

theorem contact_same (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hs : p.seg x = p.seg y) :
    Agree (contact p x y) (markRow p.b x) (markRow p.b y) := by
  have hp := full_parallel tr hx hy hs (contact_spec p x y)
  simpa only [Nat.add_zero] using parallel_return p hx hy (contact_le p x y) hp
    (e := 0) (by have := p.half;omega) (by rw [E_zero,E_zero])

theorem Quiet.contact_follow (w : Quiet p G) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hs : p.seg x = p.seg y) :
    Agree (contact p x y) (followMark p x) (followMark p y) := by
  apply parallel_return p hx hy (contact_le p x y)
    (full_parallel w.trail hx hy hs (contact_spec p x y)) (by have := w.room;omega)
  rw [w.localMark _ hx,w.localMark _ hy,
    show p.α x = p.α y from congrArg (fun z : RTree => layer z.P p.raw) hs]

theorem distinct_early (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hs : p.seg x ≠ p.seg y) : ¬ Agree p.d (markRow p.b x) (markRow p.b y) :=
  fun e => hs (P_injective ((segment_test tr hx hy e).eq_of_bound
    ((p.seg x).P_degree.trans_eq (p.order hx)) ((p.seg y).P_degree.trans_eq (p.order hy))))

end StanleyM3.Three

