module
public import StanleyM3.M3.Jets

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul)
def L2 (i j : ℕ) (F : R) := pderiv i F * pderiv j F - F*pderiv i (pderiv j F)
def L3 (i j k : ℕ) (F : R) := 2*pderiv i F*L2 j k F - F*pderiv i (L2 j k F)

theorem L2_mul (i j : ℕ) (F G : R) :
    L2 i j (F*G) = L2 i j F*G^2 + L2 i j G*F^2 := by
  simp only [L2,pderiv_mul,map_add];ring

theorem L3_mul (i j k : ℕ) (F G : R) :
    L3 i j k (F*G) = L3 i j k F * G^3 + L3 i j k G * F^3 := by
  simp only [L3,L2_mul,pow_two,pderiv_mul,map_add];ring

def Rule (f : R → R) (d : ℕ) := ∀ F G, f (F*G) = f F*G^d + f G*F^d

theorem deriv_rule (i : ℕ) : Rule (pderiv i) 1 := by
  intro F G;rw [pderiv_mul,pow_one,pow_one,mul_comm F]

variable {f : R → R}
theorem Rule.one (hr : Rule f d) : f 1 = 0 := by
  have e := hr 1 1
  rw [one_pow,mul_one,mul_one,left_eq_add] at e
  exact e

variable {S : Type} [CommRing S] (π : R →+* S)

theorem Rule.unit_sum (hr : Rule f d) (h : ∀ x : RTree, IsUnit (π x.Q)) (l : Multiset RTree) :
    π (f (forest l)) = π (forest l)^d *
      (l.map fun x => π (f x.Q) * Ring.inverse (π x.Q)^d).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [hr.one]
  | cons x l ih =>
    rw [forest_cons,hr _ _,map_add,map_mul,map_mul,map_pow,map_pow,ih,map_mul,mul_pow,
      Multiset.map_cons,Multiset.sum_cons]
    have e := congrArg (fun y => y^d) (Ring.mul_inverse_cancel (π x.Q) (h x))
    rw [mul_pow,one_pow] at e
    conv_lhs => lhs; rw [← mul_one (π (f x.Q) * _),← e]
    ring

theorem Rule.matched (hr : Rule f d) (hu : ∀ x : RTree, IsUnit (π x.Q))
    (hg : IsUnit (π (forest (l+u)))) (hz : f (forest u) = 0) (hz' : f (forest v) = 0)
    (he : π (forest (l+u)) = π (forest (h+v)))
    (he' : π (f (forest (l+u))) = π (f (forest (h+v)))) :
    (l.map fun x => π (f x.Q)*Ring.inverse (π x.Q)^d).sum =
    (h.map fun x => π (f x.Q)*Ring.inverse (π x.Q)^d).sum := by
  have e (t w : Multiset RTree) (hw : f (forest w) = 0) :
      π (f (forest (t+w))) = π (forest (t+w))^d *
        (t.map fun x => π (f x.Q) * Ring.inverse (π x.Q)^d).sum := by
    rw [forest_add,hr _ _,hw,zero_mul,add_zero,map_mul,hr.unit_sum π hu,map_pow,map_mul,mul_pow]
    ring
  rw [e _ _ hz,e _ _ hz',← he] at he'
  exact (hg.pow d).mul_left_cancel he'


theorem Agree.Ltwo (h : Agree n F G) (i j : ℕ) :
    Agree (n-i-j) (L2 i j F) (L2 i j G) := by
  refine Agree.sub (Agree.mul ((h.pd i).mono (by omega)) ((h.pd j).mono (by omega)))
    (Agree.mul (h.mono (by omega)) (((h.pd j).pd i).mono (by omega)))

theorem Agree.Lthree (h : Agree n F G) (i j k : ℕ) :
    Agree (n-i-j-k) (L3 i j k F) (L3 i j k G) := by
  refine Agree.sub (Agree.mul ((Agree.refl _ _).mul ((h.pd i).mono (by omega)))
    ((h.Ltwo j k).mono (by omega)))
    (Agree.mul (h.mono (by omega)) (((h.Ltwo j k).pd i).mono (by omega)))

theorem L2_zero (e : pderiv j F = 0) (i : ℕ) : L2 i j F = 0 := by simp [L2,e]
theorem L3_zero (e : pderiv k F = 0) (i j : ℕ) : L3 i j k F = 0 := by simp [L3,L2_zero e]

theorem L2_linear (h : pderiv i (pderiv j F) = 0) :
    L2 i j F = pderiv i F * pderiv j F := by rw [L2,h,mul_zero,sub_zero]

theorem L3_linear (h : pderiv j (pderiv k F) = 0) (h' : pderiv i (pderiv k F) = 0)
    (h'' : pderiv i (pderiv j F) = 0) :
    L3 i j k F = 2*(pderiv i F * pderiv j F * pderiv k F) := by
  rw [L3,L2_linear h,pderiv_mul,h',h'']
  ring

theorem slope_zeroth (h : x.order = a) (hr : a < 2*r) (hi : r ≤ i) :
    pderiv i (slope r x) = 0 :=
  Connected.pderiv_of_degree ((slope_bound h r).trans_lt (by omega))

theorem Pair.win (q : Pair a m s l h u v) :
    Agree ((m-1)*a+s+1) (forest (l+u)) (forest (h+v)) := by
  rw [forest_add,forest_add];exact q.interval


structure Precision (n : ℕ) (π : R →+* S) : Prop where
  eq : ∀ {F G}, π F = π G ↔ Agree n F G
  unit : ∀ l, IsUnit (π (forest l))
  attach : ∀ x : RTree, IsUnit (π x.Q)

theorem precision (n : ℕ) : Precision (S:=Jet n) n (jet n).toRingHom :=
  ⟨fun {_ _} => jet_eq, jforest n, jQ n⟩

variable {π} (J : Precision n π)
include J
theorem Precision.log_row (q : Pair a m s l h u v) (hr : Rule f k)
    (hz : f (forest u) = 0) (hz' : f (forest v) = 0)
    (hn : n ≤ (m-1)*a+s+1)
    (he : Agree n (f (forest (l+u))) (f (forest (h+v)))) :
    (l.map fun x => π (f x.Q)*Ring.inverse (π x.Q) ^ k).sum =
    (h.map fun x => π (f x.Q)*Ring.inverse (π x.Q) ^ k).sum :=
  hr.matched π J.attach (J.unit _) hz hz' (J.eq.mpr (q.win.mono hn)) (J.eq.mpr he)

end StanleyM3.M3
