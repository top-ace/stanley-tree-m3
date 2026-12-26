module
public import StanleyM3.Triangle.Coefficients

@[expose] public section
noncomputable section
namespace StanleyM3.Triangle
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint
open MvPolynomial (pderiv)
open scoped Classical
variable {a m s c k i j n r e g b z : ℕ} {l h u v T : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {P : Record q} {strong : Bool}
variable (tr : Trail q strong P)

theorem Site.of_next (hn : P.Next e) (hr : r=a-(P.b+e)) (hb : LocalBudget a P.b e) :
    Site P r e := ⟨hb,hr,hn.bounded,hn.earlier⟩

theorem Site.of_quiet (hn : P.Quiet e) (he : e≤P.geo)
    (hr : r=a-(P.b+e)) (hb : LocalBudget a P.b e) : Site P r e :=
  ⟨hb,hr,he,fun _ hi j hj => hn j (hj.trans hi.le)⟩

variable (p : Site P r e)
include tr p

/-- A direct coefficient reading of (triD). The named marks are
p_r through p_{r+g} and are set to zero after extraction. -/
theorem triD_coeff (hg : g+2*r=a) :
    ∃ c : ℕ → ℕ → Series, ∀ n ≤ g, ∀ x∈l+h, ∀ y∈l+h,
      double (Icc r (r+g)) r (r+(g-n)) x - double (Icc r (r+g)) r (r+(g-n)) y =
        C ((simple (Icc r (r+g)) r x-simple (Icc r (r+g)) r y).coeff n)*X^n +
          ∑ i∈range n,c n i*(C ((simple (Icc r (r+g)) r x-
            simple (Icc r (r+g)) r y).coeff i)*X^i) := by
  obtain ⟨c,hc⟩ := triD tr p hg
  refine ⟨c,fun n hn x hx y hy => ?_⟩
  have hs : ∀ i∈Icc r (r+g),r ≤ i := fun i hi => (mem_Icc.mp hi).1
  have hr : r ∈ Icc r (r+g) := by simp
  have hj : r+(g-n) ∈ Icc r (r+g) := mem_Icc.mpr (by omega)
  have hh : a < 3*r := by have := p.new;have := p.room.third;omega
  have he (i : ℕ) (hi : i≤n) :
      (simple (Icc r (r+g)) r x-simple (Icc r (r+g)) r y).coeff i =
        (deriv r x-deriv r y).coeff i := by
    rw [coeff_sub,coeff_sub,simple_eq hs hr (by omega),simple_eq hs hr (by omega)]
  rw [double_eq hs hr hj (q.maximal _ hx) hh,double_eq hs hr hj (q.maximal _ hy) hh,
    hc _ hn _ hx _ hy,he n le_rfl]
  congr 1
  exact sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi).le]


omit tr p in
theorem eliminate {S I : Type*} [CommRing S] (B D : ℕ → I → S)
    (A : ℕ → ℕ → S) (h : ∀ n<g, ∀ i,D n i=B n i+∑ j∈range n,A n j*B j i)
    (b : ℕ → S) :
    ∃ c : ℕ → S, ∀ i, (∑ j∈range g,b j*B j i)=∑ j∈range g,c j*D j i := by
  induction g generalizing b with
  | zero => exact ⟨fun _ => 0,fun i => by simp⟩
  | succ g ih =>
    obtain ⟨c,hc⟩ := ih (fun n hn => h n (by omega)) (fun j => b j-b g*A g j)
    refine ⟨fun j => if j=g then b g else c j,fun i => ?_⟩
    dsimp only
    rw [sum_range_succ,sum_range_succ,ite_eq_left rfl,h g (by omega)]
    have he : ∑ j∈range g,(if j=g then b g else c j)*D j i=∑ j∈range g,c j*D j i :=
      sum_congr rfl fun j hj => by rw [ite_eq_right (mem_range.mp hj).ne]
    rw [he,← hc]
    simp only [sub_mul,sum_sub_distrib,mul_add,mul_sum,mul_assoc]
    ring

/-- The actual elimination uses polynomial coefficients and a single
choice valid for every pair of rows. -/
theorem isolate_repeated (hg : g+2*r=a) :
    ∃ c : ℕ → Series, ∀ x∈l+h, ∀ y∈l+h,
      ordinaryD r r x - ordinaryD r r y +
        ∑ i∈range g,c i*(ordinaryD r (r+(g-i)) x - ordinaryD r (r+(g-i)) y) =
        C ((deriv r x-deriv r y).coeff g)*X^g := by
  obtain ⟨A,hA⟩ := triD tr p hg
  let I := {x : RTree // x∈l+h}
  let B (i : ℕ) (v : I×I) := C ((deriv r v.1.1-deriv r v.2.1).coeff i)*X^i
  let D (i : ℕ) (v : I×I) := ordinaryD r (r+(g-i)) v.1.1 - ordinaryD r (r+(g-i)) v.2.1
  obtain ⟨c,hc⟩ := eliminate (g:=g) B D A
    (fun n hn t => hA n hn.le _ t.1.2 _ t.2.2) (A g)
  refine ⟨fun i => -c i,fun x hx y hy => ?_⟩
  have he := hA g le_rfl x hx y hy
  rw [tsub_self,add_zero] at he
  have ht := hc (⟨x,hx⟩,⟨y,hy⟩)
  dsimp only [B,D] at ht
  rw [he,ht]
  rw [add_assoc,← sum_add_distrib,sum_eq_zero,add_zero]
  intro i hi
  dsimp only
  ring

end StanleyM3.Triangle
