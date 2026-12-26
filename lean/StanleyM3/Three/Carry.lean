module
public import StanleyM3.Three.Source

/-! Carry the last distinguishing coefficient through an arbitrary
number of common intervening segments. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]}

theorem Step.append_same (w : Step p z) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hs : z.seg x = z.seg y) (hi : p.b < i) (hi' : i ≤ z.b) (hp : Present x i) :
    ∃ P, route x i = route x p.b ++ P ∧ route y i = route y p.b ++ P := by
  rcases hi'.eq_or_lt with e|e
  · obtain ⟨P,hP⟩ := w.bridge
    refine ⟨P ++ [z.seg y],?_,?_⟩
    · rw [e,(z.segment_eq hx).1,(hP x hx).1,hs,List.append_assoc]
    rw [e,(z.segment_eq hy).1,(hP y hy).1,List.append_assoc]
  have ha := z.half
  have hu : p.b+(i-p.b) = i := by omega
  have hv : Present y i := (show Present x i = Present y i from
    q.table.present q.maximal (by omega) x hx y hy).mp hp
  have hx' := (local_present (p.present hx) (j := i-p.b) (by rw [q.maximal _ hx];omega)).mpr
    (by rwa [hu])
  have hy' := (local_present (p.present hy) (j := i-p.b) (by rw [q.maximal _ hy];omega)).mpr
    (by rwa [hu])
  have he := (w.next.through hx hy).route_eq
    (show i-p.b ≤ z.b-p.b-1 by omega) (by rw [p.lower_order hx];omega)
  refine ⟨route (bottom p.b x) (i-p.b),?_,?_⟩
  · simpa only [hu,bottom] using (local_route (p.present hx) hx' (by rw [q.maximal _ hx];omega)).1
  rw [bottom,he]
  simpa only [hu] using (local_route (p.present hy) hy' (by rw [q.maximal _ hy];omega)).1

theorem Source.carry (r : Source p x y j d n f) (w : Step p z)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hs : z.seg x = z.seg y) : Source z x y j d n f := by
  have ha := z.half
  have hb := w.lt
  have hd := w.size
  have hh := w.descending
  have hj := r.upto
  have hn : z.d ≤ n := by
    have := p.raw_le
    have := p.geo_lt
    rcases r.step with h|h <;> omega
  refine ⟨r.late,by omega,.inr ⟨by omega,hn⟩,r.actual,r.changed,r.small,r.degree,r.positive,r.ne,?_,?_⟩
  · intro i hi
    rcases le_or_gt i p.b with he|he
    · exact r.similar i he
    by_cases hp : Present x i
    · obtain ⟨P,hx',hy'⟩ := w.append_same hx hy hs he hi hp
      rw [hx',hy']
      exact (r.similar _ le_rfl).append (.refl ..)
    have hv : ¬Present y i := by
      rwa [show Present y i = Present x i from q.table.present q.maximal (by omega) _ hy _ hx]
    simp only [route,dite_eq_right hp,dite_eq_right hv]
    exact .refl ..
  intro i hi hp
  rcases le_or_gt i p.b with he|he
  · exact r.value _ he hp
  obtain ⟨P,hx',hy'⟩ := w.append_same hx hy hs he hi hp
  have hv : Close n (pathProd x p.b) (pathProd y p.b) := (r.similar _ le_rfl).product
  have heq (x : RTree) (hx : route x i = route x p.b ++ P) :
      pathProd x i = pathProd x p.b * geom (off P) := by
    rw [pathProd,Path.product,hx,off_append,map_mul];rfl
  rw [heq _ hx',heq _ hy',hv.edge,geom_zero (off_zero _),mul_one,r.value _ le_rfl (p.present hx),
    ite_eq_left hj,ite_eq_left (by omega)]

theorem Journey.source (w : Journey q p) (hx : x ∈ l) (hy : y ∈ h) :
    ∃ j d n f, Source p x y j d n f := by
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  induction w with
  | second tr hb hd => exact source_here tr hb hx' hy' (hd _ hx _ hy)
  | @step p z old adj ih =>
    by_cases he : z.seg x = z.seg y
    · obtain ⟨j,d,n,f,hf⟩ := ih
      exact ⟨j,d,n,f,hf.carry adj hx' hy' he⟩
    exact source_here adj.trail (old.later.trans adj.lt) hx' hy' he

end StanleyM3.Three

