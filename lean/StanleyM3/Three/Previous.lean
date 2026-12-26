module
public import StanleyM3.Three.LocalError

/-! For a later record the previous branch is large enough that
its first outer completion has not yet been reached. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {W : Space}

namespace Step
variable (w : Step p z)
include w

theorem bottom_layer (h₁ : (1:V) ∈ W) (hc : track D (signal p) 0 ∈ W) :
    D.col (fun x => layer (bottom p.b x).P (z.b-p.b)) ∈ W := by
  rcases w.tight.eq_or_lt with he|he
  · rw [he]
    have hα := lead_member w.old h₁ hc
    have hβ : D.col (fun x => -p.α x) ∈ W := by
      rw [show D.col (fun x => -p.α x) = -D.col p.α from map_neg D.col p.α]
      exact W.neg_mem hα
    apply linear_shift D h₁ _ hβ
    intro x hx y hy
    rw [bottom_lead w.old hx hy];ring
  exact linear_common D h₁ fun _ hx _ hy => bottom_agree w.old hx hy _ he

theorem local_space (h₁ : (1:V) ∈ W) (hc : track D (signal p) 0 ∈ W)
    (hs : D.InSpace W (segmentP z)) :
    D.InSpace W (localError (bottom p.b) (z.b-p.b)) := by
  obtain ⟨P,hP⟩ := w.bridge
  have ha := z.half
  have hb := w.lt
  have hu (x) (hx : x ∈ l+h) : 2*(z.b-p.b) < (bottom p.b x).order := by
    rw [bottom,p.lower_order hx]; omega
  apply local_error z P w.next.pos (fun _ hx => w.next.actual (by omega) hx) hu
    (fun _ hx => (hP _ hx).2.2) (fun _ hx => (hP _ hx).2.1) _ h₁ hs (w.bottom_layer h₁ hc)
  intro x hx y hy
  exact (w.next.through hx hy).earlier_eq (hu _ hx) ((bottom_agree w.old hx hy).mono w.tight)

theorem path_product (hx : x ∈ l+h) :
    routeProduct z.b x = routeProduct p.b x * routeProduct (z.b-p.b) (bottom p.b x) := by
  have ha := z.half
  have hb := w.lt
  have he := (local_route (p.present hx) (w.next.actual (by omega) hx)
    (by rw [q.maximal x hx];omega)).1
  rw [show p.b+(z.b-p.b)=z.b by omega] at he
  rw [routeProduct,Path.product,he,off_append]
  rfl

theorem before_completion (hx : x ∈ l+h) :
    Agree (z.d+z.raw) (errorMark z x)
      (routeProduct p.b x * localError (bottom p.b) (z.b-p.b) x) := by
  have h₁ := w.size
  have h₂ := w.lower
  have h₃ := z.raw_lt
  have ha := z.half
  have hb := w.lt
  have he := return_mark p hx (e := z.b-p.b) (by omega)
  rw [show p.b+(z.b-p.b)=z.b by omega] at he
  rw [errorMark,w.path_product hx,localError,mul_sub]
  exact (he.mono (by omega)).sub (Agree.refl _ _)

theorem local_low (hx : x ∈ l+h) :
    Agree z.d (localError (bottom p.b) (z.b-p.b) x) 0 := by
  have he := ((w.before_completion hx).symm.mono (Nat.le_add_right _ _)).trans (mark_error z hx)
  apply Agree.cancel (H := routeProduct p.b x) _ (off_start _)
  rwa [zero_mul,mul_comm]

theorem supply (D : Deck 3 l h) : Supplies z D (signal p) := by
  refine ⟨observe w.old,?_⟩
  intro W h₁ hc hs
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  have hh := (w.local_space h₁ hc hs).fixed (routeProduct p.b y)
  have he : Held D W (z.d+z.raw)
      (fun x => routeProduct p.b y * localError (bottom p.b) (z.b-p.b) x) := fun i _ => hh i
  apply he.congr
  intro x hx
  have hm := mul_vanish (w.local_low hx)
    ((route_agree w.old hy' hx).mono (z.raw_lt.le.trans w.descending))
  rw [mul_comm,mul_comm (localError ..)] at hm
  exact hm.trans (w.before_completion hx).symm

end Step

theorem supply (tr : Trail q true p) (D : Deck 3 l h) : ∃ T, Supplies p D T := by
  rcases initial_or_step tr with he|⟨z,w⟩
  · exact ⟨_,initial_supply p he D⟩
  exact ⟨_,w.supply D⟩

end StanleyM3.Three

