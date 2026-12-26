module
public import StanleyM3.Triangle.Combine

@[expose] public section
noncomputable section
namespace StanleyM3.Triangle
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint
open MvPolynomial (pderiv)
open scoped Classical
variable {a m s c k i j n r e g b z : ℕ} {l h u v T : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {P : Record q} {strong : Bool}
variable (tr : Trail q strong P)

/-- Local data at the old cut. No assumption about whether the next
position actually varies is needed. -/
structure Site (P : Record q) (r e : ℕ) : Prop where
  room : LocalBudget a P.b e
  new : r=a-(P.b+e)
  bound : e≤P.geo
  before : ∀ n<e,P.Quiet n

variable (p : Site P r e)
include tr p

theorem Site.older_local (hj : r<j) (hj' : j≤a-P.b)
    (hx : x∈l+h) (hy : y∈l+h) :
    deriv j (Path.lower x P.b) = deriv j (Path.lower y P.b) := by
  have := p.new
  have := p.bound
  have := p.room.inner
  let i := a-P.b-j
  have hi : i<e := by unfold i;omega
  have hh := P.corrected_common tr (p.before i hi) (by omega) (by omega) _ hx _ hy
  rw [Record.corrected,Record.corrected,Record.defect,Record.defect,ite_eq_right
    (by omega : i≠P.geo),ite_eq_right (by omega : i≠P.geo),add_zero,add_zero,
    ← local_deriv P hx,← local_deriv P hy,show a-(P.b+i)=j by unfold i;omega] at hh
  exact hh

theorem Site.older_global (hj : r<j) (hj' : j≤a-P.b)
    (hx : x∈l+h) (hy : y∈l+h) :
    Close e (deriv j x) (deriv j y) := by
  have := p.new
  have := p.bound
  have := p.room.outer
  let i := a-P.b-j
  have hi : i<e := by unfold i;omega
  have h₁ (x) (hx : x∈l+h) : Close e (deriv j x)
      (P.L x * deriv j (Path.lower x P.b)) := by
    have hv := P.transfer_geom hx (e:=i) (by omega)
    rw [Record.B,markAt,E_eq (q.maximal _ hx),← local_deriv P hx,
      show a-(P.b+i)=j by unfold i;omega] at hv
    exact hv.mono (by have := P.geo_lt;omega)
  refine (h₁ x hx).trans (Close.trans ?_ (h₁ y hy).symm)
  rw [Site.older_local tr p hj hj' hx hy]
  exact ((P.current tr.prior hx hy).product.mono p.bound).mul_right _


theorem Site.expansion (hj : r≤j) (ha : n+r+j=a) : Expansion (l+h) r n (adjusted r j n) := by
  have := p.new
  have := p.room.outer
  have := p.room.inner
  have := p.room.second
  have := p.bound
  have h₀ : j ≤ a-P.b := by omega
  apply collect q.maximal (by omega) hj ha
  · intro hj x hx y hy
    exact (p.older_global tr hj h₀ hx hy).coeff (by omega)
  intro t ht
  exact through_mix tr (by omega) hj h₀ (by omega) (by omega)
    fun hj _ hx _ hy => by rw [p.older_local tr hj h₀ hx hy];exact Close.refl ..

theorem Site.row (hg : g+2*r=a) (hn : n≤g) :
    ∃ c : ℕ → Series, ∀ x∈l+h, ∀ y∈l+h,
      ordinaryD r (r+(g-n)) x - ordinaryD r (r+(g-n)) y =
        C ((deriv r x-deriv r y).coeff n)*X^n +
          ∑ i∈range n,c i*(C ((deriv r x-deriv r y).coeff i)*X^i) := by
  obtain ⟨c,hc⟩ := p.expansion tr (Nat.le_add_right r (g-n)) (by omega : n+r+(r+(g-n))=a)
  refine ⟨c,fun x hx y hy => ?_⟩
  rw [← hc _ hx _ hy,adjusted,adjusted,coeff_sub,map_sub]
  ring

/-- The common unitriangular system of equation (triD) simultaneously
for all q, including the repeated-mark row q=g. -/
theorem triD (hg : g+2*r=a) :
    ∃ c : ℕ → ℕ → Series, ∀ n ≤ g, ∀ x∈l+h, ∀ y∈l+h,
      ordinaryD r (r+(g-n)) x - ordinaryD r (r+(g-n)) y =
        C ((deriv r x-deriv r y).coeff n)*X^n +
          ∑ i∈range n,c n i*(C ((deriv r x-deriv r y).coeff i)*X^i) := by
  choose! c hc using (fun n (hn : n≤g) => p.row tr hg hn)
  exact ⟨c,hc⟩

end StanleyM3.Triangle
