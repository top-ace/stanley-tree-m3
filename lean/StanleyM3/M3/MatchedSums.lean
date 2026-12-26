module
public import StanleyM3.M3.LogRows

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv)
open Connected (pderiv_forest)
variable {S : Type} [CommRing S] {π : R →+* S} {f g : RTree → S}

def Match (l h : Multiset RTree) (f : RTree → S) := (l.map f).sum = (h.map f).sum

theorem Match.congr (e : Match l h f) (hh : ∀ x ∈ l+h, f x = g x) : Match l h g := by
  have hl : l.map f = l.map g :=
    Multiset.map_congr rfl fun x hx => hh _ (Multiset.mem_add.mpr (.inl hx))
  have hr : h.map f = h.map g :=
    Multiset.map_congr rfl fun x hx => hh _ (Multiset.mem_add.mpr (.inr hx))
  unfold Match at *
  rwa [← hl,← hr]

theorem Match.plus (e : Match l h f) (e' : Match l h g) :
    Match l h (fun x => f x + g x) := by
  unfold Match at *
  rw [Multiset.sum_map_add,Multiset.sum_map_add,e,e']

theorem Match.minus (e : Match l h f) (e' : Match l h g) :
    Match l h (fun x => f x - g x) := by
  unfold Match at *
  rw [Multiset.sum_map_sub,Multiset.sum_map_sub,e,e']

theorem scalar_sum (b : S) (l : Multiset RTree) (f : RTree → S) :
    (l.map (fun x => b*f x)).sum = b*(l.map f).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih => simpa [mul_add] using congrArg (b*f x + ·) ih

theorem Match.scale (e : Match l h f) (b : S) :
    Match l h (fun x => b*f x) := by
  unfold Match at *
  rw [scalar_sum,scalar_sum,e]

theorem Match.cancel {b : S} (hb : IsUnit b) (e : Match l h (fun x => b*f x)) :
    Match l h f := by
  unfold Match at *
  rw [scalar_sum,scalar_sum] at e
  exact hb.mul_left_cancel e

theorem two_unit (π : R →+* S) : IsUnit (2:S) := by
  simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map
    (π.comp (algebraMap ℚ R)))

def revQ (π : R →+* S) (x : RTree) := Ring.inverse (π x.Q)

variable (J : Precision n π) (q : Pair a m s l h u v)
include J q

theorem Precision.m1 (hc : Clear r u v) (hn : n+r ≤ (m-1)*a+s+1) :
    Match l h (fun x => π (slope r x) * revQ π x) := by
  have H := J.log_row q (deriv_rule r)
    (pderiv_forest fun z hz => hc z (by simp [hz]))
    (pderiv_forest fun z hz => hc z (by simp [hz])) (by omega)
    ((q.win.pd r).mono (by omega))
  simpa only [pow_one,Match,slope,revQ] using H

theorem Precision.m2 (hc : Clear r u v) (hi : r ≤ i) (hw : a < 2*r)
    (hn : n+i+r ≤ (m-1)*a+s+1) :
    Match l h (fun x => π (slope i x)*π (slope r x)*revQ π x^2) := by
  have hr : Rule (L2 i r) 2 := L2_mul i r
  refine Match.congr (J.log_row q hr
    (L2_zero (pderiv_forest fun z hz => hc z (by simp [hz])) i)
    (L2_zero (pderiv_forest fun z hz => hc z (by simp [hz])) i)
    (by omega) ((q.win.Ltwo i r).mono (by omega))) ?_
  intro z hz
  rw [L2_linear (show pderiv i (pderiv r z.Q) = 0 from slope_zeroth (q.maximal z hz) hw hi),map_mul]
  rfl

theorem Precision.m3 (hc : Clear r u v) (hi : r ≤ i) (hj : r ≤ j) (hw : a < 2*r)
    (hn : n+i+j+r ≤ (m-1)*a+s+1) :
    Match l h (fun x => π (slope i x)*π (slope j x)*π (slope r x)*revQ π x^3) := by
  have hr : Rule (L3 i j r) 3 := L3_mul i j r
  apply Match.cancel (two_unit π)
  refine Match.congr (J.log_row q hr
    (L3_zero (pderiv_forest fun z hz => hc z (by simp [hz])) i j)
    (L3_zero (pderiv_forest fun z hz => hc z (by simp [hz])) i j)
    (by omega) ((q.win.Lthree i j r).mono (by omega))) ?_
  intro z hz
  have e (p q' : ℕ) (hp : r ≤ p) (hq : r ≤ q') : pderiv p (pderiv q' z.Q) = 0 :=
    Connected.pderiv_of_degree ((slope_bound (q.maximal z hz) q').trans_lt (by omega))
  rw [L3_linear (e j r hj le_rfl) (e i r hi le_rfl) (e i j hi hj)]
  simp only [map_mul,map_ofNat,slope,revQ]
  ring

end StanleyM3.M3
