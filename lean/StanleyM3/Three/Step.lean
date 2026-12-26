module
public import StanleyM3.Three.PathWeights

/-! A step under the strengthened spacing bound. The route between
its two varying segments is independent of the row. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a m s c k l h u v} {p z : Record q}


structure Step (p z : Record q) : Prop where
  old : Trail q true p
  next : p.Next (z.b-p.b)
  tight : z.b-p.b ≤ p.raw

namespace Step
variable (w : Step p z)
include w

theorem lt : p.b < z.b := by have := w.next.pos;omega
theorem size : z.d ≤ z.b-p.b := Record.ordered w.lt
theorem descending : z.d ≤ p.raw := w.size.trans w.tight
theorem short : z.b-p.b < k := w.tight.trans_lt (p.raw_lt.trans_le w.old.small)
theorem lower : z.b-p.b < p.d := w.tight.trans_lt p.raw_lt
theorem trail : Trail q true z := .step w.old w.next (fun _ => w.tight)

theorem bridge :
    ∃ P : List RTree, ∀ x ∈ l+h,
      route x (z.b-z.d) = route x p.b ++ P ∧
      route (bottom p.b x) (z.b-p.b) = P ++ [z.seg x] ∧
      p.new (z.b-p.b) x = Path.plug P (z.seg x) := by
  have ha := z.half
  have hb := w.lt
  have he : p.b+(z.b-p.b) = z.b := by omega
  obtain ⟨i,hi,hc⟩ := w.next.last (by omega)
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  let P := route (bottom p.b y) i
  refine ⟨P,?_⟩
  intro x hx
  have hX := q.maximal _ hx
  have hs : route (Path.lower x p.b) i = P :=
    (w.next.through hx hy').route_eq (by omega) (by rw [p.lower_order hx]; omega)
  have hh := lastSeg_eq (hc _ hx) (by rw [p.lower_order hx];omega)
  have hr := (local_route (p.present hx) (hc _ hx).2.1 (by omega)).1
  rw [he,hh.1,hs,← List.append_assoc] at hr
  have hd := (z.segment_eq hx).1
  rw [hr] at hd
  have len : (route x p.b ++ P).length = (route x (z.b-z.d)).length := by
    have hh := congrArg List.length hd
    simp only [List.length_append,List.length_singleton] at hh ⊢
    omega
  have hp := List.append_inj_left hd len
  have hz := List.append_inj_right hd len
  have ht : lastSeg (z.b-p.b) (Path.lower x p.b) = z.seg x := by simpa using hz
  exact ⟨hp.symm,by rw [bottom,hh.1,hs,ht],by rw [Record.new,hh.2.2.2,hs,ht]⟩

theorem route_step : ∃ C : R, layer C 0 = 1 ∧ ∀ x ∈ l+h,
    routeProduct (z.b-z.d) x = C * routeProduct p.b x := by
  obtain ⟨P,hP⟩ := w.bridge
  refine ⟨off P,off_zero _,?_⟩
  intro x hx
  rw [routeProduct,Path.product,(hP x hx).1,off_append,mul_comm]
  rfl

end Step

theorem initial_path (p : Record q) (hb : p.b = k) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    route x (p.b-p.d) = route y (p.b-p.d) := by
  have hs := q.failure.before.upper.same hx hy ((q.maximal _ hx).trans (q.maximal _ hy).symm)
  exact hs.route_eq (by have := p.geo_le;omega)
    (by rw [q.maximal _ hx];have := p.half;omega)

theorem initial_or_step (h : Trail q true z) : z.b = k ∨ ∃ p : Record q, Step p z := by
  cases h with
  | initial _ he => exact .inl he
  | step old adj hs => exact .inr ⟨_,old,adj,hs rfl⟩

end StanleyM3.Three

