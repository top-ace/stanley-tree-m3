module
public import StanleyM3.Three.Approximate

/-! Reduction of the two normalized mark columns to the polynomial
and its product with the leading residue. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


theorem route_approx (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.d (routeProduct p.b y) (routeProduct (p.b-p.d) x * segmentP p y) := by
  rw [route_segment hy p]
  exact (head_agree tr hy hx).mul (Agree.refl _ _)

theorem mark_approx (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.d (markRow p.b y) (routeProduct (p.b-p.d) x * segmentP p y) :=
  (mark_route p hy).trans (route_approx tr hx hy)

theorem measured_portion (tr : Trail q true p) :
    Measured a k (p.d-p.raw) l h (portion p) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  let C := routeProduct (p.b-p.d) x
  let A := tail p.raw (C * segmentP p x) - wt C * portion p x
  refine ⟨wt C,(route_zero _ _).trans_ne one_ne_zero,_,(observe tr).minus
    (Observable.fixed _ _ _ _ A),?_⟩
  intro y hy
  have ht := tail_precision ((mark_approx tr hx' hy).mono
    (show p.raw+(p.d-p.raw) ≤ p.d by have := p.raw_lt;omega))
  have he : tail p.raw (C * segmentP p y) = A + wt C * portion p y := by
    unfold A portion segmentP
    linear_combination scalar_tail (p.raw_agree hy hx') C
  change X^(p.d-p.raw) ∣ tail p.raw (markRow p.b y) - tail p.raw (C*segmentP p y) at ht
  rw [he] at ht
  change X^(p.d-p.raw) ∣ wt C * portion p y - (tail p.raw (markRow p.b y) - A)
  rw [show wt C * portion p y - (tail p.raw (markRow p.b y) - A) =
    -(tail p.raw (markRow p.b y) - (A+wt C * portion p y)) by ring]
  exact dvd_neg.mpr ht

namespace Quiet
variable (w : Quiet p G)
include w

theorem corrected_approx (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.d (corrected p G y) ((routeProduct (p.b-p.d) x * segmentP p y)*p.α y) := by
  apply ((w.expansion hy).mono (show p.d ≤ p.d+p.raw by omega)).trans
  simpa only [add_zero] using ((route_approx w.trail hx hy).mul (Agree.refl _ (p.α y))).add
    ((mark_error p hy).vanish_right G)

theorem measured_weighted : Measured a k (p.d-p.raw) l h (weighted p) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  let A := routeProduct (p.b-p.d) x
  refine ⟨wt A,(route_zero _ _).trans_ne one_ne_zero,_,w.observable,?_⟩
  intro y hy
  have ht := tail_precision ((w.corrected_approx hx' hy).symm.mono
    (show p.raw+(p.d-p.raw) ≤ p.d by have := p.raw_lt;omega))
  rw [tail_pure (alpha_weight _ _),map_mul,mul_left_comm] at ht
  exact ht

theorem disjoint_contra (hd : p.disjoint) (he : l.map p.α = h.map p.α) : False := by
  have hn : p.d-p.raw ≤ k := (Nat.sub_le _ _).trans w.trail.small
  have hu := measured_portion w.trail
  have hz := w.measured_weighted
  exact (EndData.mk he (hu.first q hn) (hu.square q hn)
      (hz.joint q hu hn) (hz.square q hn)).impossible hd

end Quiet
end StanleyM3.Three

