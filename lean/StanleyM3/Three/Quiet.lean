module
public import StanleyM3.Three.Normalized

/-! Absence of a new variation fixes the local mark up to the
negative of the current first coefficient, even if the position
itself is absent. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a m s c k l h u v} {p z : Record q}


def Proceed (p : Record q) := ∃ e ≤ p.raw, p.Next e

structure Quiet (p : Record q) (G : R) : Prop where
  trail : Trail q true p
  room : 2*(p.b+p.raw) < a
  localMark : ∀ x ∈ l+h, E (bottom p.b x) p.raw = G - p.α x

def followMark (p : Record q) := markRow (p.b+p.raw)
def errorMark (p : Record q) (x : RTree) := markRow p.b x - routeProduct p.b x
def corrected (p : Record q) (G : R) (x : RTree) := G * markRow p.b x - followMark p x

theorem no_change (p : Record q) (ha : 2*(p.b+p.raw) < a) (hn : ¬Proceed p)
    (hi : i ≤ p.raw) : Common (l+h) (fun x => code (bottom p.b x) i) := by
  classical
  by_contra hv
  have h₀ : ∃ r, ¬ Common (l+h) (fun x => code (bottom p.b x) r) := ⟨i,hv⟩
  let e := Nat.find h₀
  have he : e ≤ p.raw := (Nat.find_min' h₀ hv).trans hi
  have hp : 0 < e := by
    by_contra! h
    have hz := Nat.find_spec h₀
    rw [show Nat.find h₀ = 0 by omega] at hz
    exact hz fun x _ y _ => by simp [StanleyM3.Path.code,present_zero,upper]
  exact hn ⟨e,he,hp,he.trans p.raw_le,by omega,
    fun j hj => not_not.mp (Nat.find_min h₀ hj),Nat.find_spec h₀⟩

theorem quiet (tr : Trail q true p) (ha : 2*(p.b+p.raw) < a) (hn : ¬Proceed p) :
    ∃ G, Quiet p G := by
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  refine ⟨E (bottom p.b y) p.raw + p.α y,tr,ha,?_⟩
  intro x hx
  have hs : SameThrough (bottom p.b x) (bottom p.b y) (p.raw-1) := by
    apply (sameThrough_iff ((p.lower_order hx).trans (p.lower_order hy').symm)).mpr
    intro i hi _
    exact no_change p ha hn (by omega) x hx y hy'
  have he := hs.first_eq p.raw_pos (by rw [bottom,p.lower_order hx]; omega)
    (bottom_agree tr hx hy')
  rw [extra_eq (no_change p ha hn le_rfl x hx y hy'),sub_self,add_zero,bottom_lead tr hx hy'] at he
  linear_combination he

theorem alpha_weight (p : Record q) (x : RTree) : Pure p.raw (p.α x) := layer_pure _ _

theorem mark_error (p : Record q) (hx : x ∈ l+h) : Agree p.d (errorMark p x) 0 :=
  agree_sub.mpr (mark_route p hx)

namespace Quiet
variable (w : Quiet p G)
include w

theorem follow (hx : x ∈ l+h) : Agree (p.d+p.raw) (followMark p x)
    (routeProduct p.b x * (G-p.α x)) := by
  rw [← w.localMark _ hx]
  exact return_mark _ hx (by have := w.room;omega)

theorem follow_agree (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.raw (followMark p x) (followMark p y) := by
  have h (z : RTree) : Agree p.raw (p.α z) 0 := (weight_pure (alpha_weight p z)).low
  exact ((w.follow hx).mono (by omega)).trans
    (((route_agree w.trail hx hy).mul ((Agree.refl _ G).sub ((h x).trans (h y).symm))).trans
      ((w.follow hy).mono (by omega)).symm)

theorem observable : Observable a k l h (columnAt p.raw (corrected p G)) := by
  have hf := (observe w.trail).scalar q (fun _ hx _ hy => mark_agree w.trail hx hy) G
  have hb := Observable.mark q w.room (below_k w.trail).le
    (fun _ hx _ hy => w.follow_agree hx hy)
  apply (hf.minus hb).congr
  intro x _
  rw [columnAt,columnAt,columnAt,corrected,followMark,tail_sub]

theorem expansion (hx : x ∈ l+h) :
    Agree (p.d+p.raw) (corrected p G x)
      (routeProduct p.b x * p.α x + G*errorMark p x) := by
  have he := (Agree.refl _ (G*markRow p.b x)).sub (w.follow hx)
  rw [corrected,errorMark]
  convert he using 1
  ring

end Quiet
end StanleyM3.Three

