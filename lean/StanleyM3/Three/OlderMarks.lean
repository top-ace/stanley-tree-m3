module
public import StanleyM3.Three.Parallel

/-! Old marked columns detect all earlier varying segments. It suffices
to retain positions strictly before the current record whose marks
have a common prefix through weight d-1. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


def Old (p : Record q) (i : ℕ) : Prop :=
  i < p.b ∧ Same l h p.d (markRow i)

def OldAgree (p : Record q) (x y : RTree) (n : ℕ) : Prop :=
  ∀ i, Old p i → Agree n (markRow i x) (markRow i y)

theorem segment_test (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (he : Agree n (markRow p.b x) (markRow p.b y)) :
    Agree n (segmentP p x) (segmentP p y) := by
  let r := min n p.d
  have h₁ := ((mark_approx tr hx hx).symm.mono (min_le_right n p.d)).trans
    ((he.mono (min_le_left n p.d)).trans ((mark_approx tr hx hy).mono (min_le_right n p.d)))
  rw [mul_comm,mul_comm (routeProduct ..)] at h₁
  have h₂ : Agree r (segmentP p x) (segmentP p y) := h₁.cancel (off_start _)
  by_cases hn : n ≤ p.d
  · simpa only [r,min_eq_left hn] using h₂
  rw [show r = p.d from min_eq_right (by omega)] at h₂
  have hs := h₂.eq_of_bound ((p.seg x).P_degree.trans_eq (p.order hx))
    ((p.seg y).P_degree.trans_eq (p.order hy))
  rw [hs];exact Agree.refl _ _

namespace Step
variable (w : Step p z)
include w

theorem before : Old z p.b :=
  ⟨w.lt,fun _ hx _ hy => (mark_agree w.old hx hy).mono w.descending⟩

theorem earlier (hi : Old p i) : Old z i :=
  ⟨hi.1.trans w.lt,fun _ hx _ hy => (hi.2 _ hx _ hy).mono
    (w.descending.trans p.raw_lt.le)⟩

end Step

theorem parallel_step (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hp : Parallel n (route x (p.b-p.d)) (route y (p.b-p.d)))
    (hs : Agree n (segmentP p x) (segmentP p y)) :
    Parallel n (route x p.b) (route y p.b) := by
  rw [(p.segment_eq hx).1,(p.segment_eq hy).1]
  exact hp.append (.cons ((p.order hx).trans (p.order hy).symm) hs .nil)

theorem head_parallel (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (he : OldAgree p x y n) :
    Parallel n (route x (p.b-p.d)) (route y (p.b-p.d)) := by
  induction tr with
  | initial p hb =>
    rw [initial_path p hb hx hy];exact .refl ..
  | @step p z old adj hs ih =>
    have w : Step p z := ⟨old,adj,hs rfl⟩
    obtain ⟨P,hP⟩ := w.bridge
    rw [(hP _ hx).1,(hP _ hy).1]
    apply Parallel.append _ (.refl n P)
    apply parallel_step (p := p) hx hy
    · exact ih (fun i hi => he i (w.earlier hi))
    exact segment_test old hx hy (he _ w.before)

theorem full_parallel (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hs : p.seg x = p.seg y) (he : OldAgree p x y n) :
    Parallel n (route x p.b) (route y p.b) :=
  parallel_step (p := p) hx hy (head_parallel tr hx hy he)
    (by rw [segmentP,segmentP,hs];exact Agree.refl _ _)

theorem parallel_bottom (p : Record q) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : n ≤ k) (hp : Parallel n (route x p.b) (route y p.b)) :
    Agree n (bottom p.b x).P (bottom p.b y).P := by
  have he := (route_factor p hx).symm.trans
    ((show Agree k x.P y.P from fun _ hi => q.common _ hi x hx y hy).trans (route_factor p hy))
  have hh := (he.mono hn).trans (hp.product.symm.mul (Agree.refl n _))
  rw [mul_comm,mul_comm (off ..)] at hh
  exact hh.cancel (off_start _)

end StanleyM3.Three

