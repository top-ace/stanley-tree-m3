module
public import StanleyM3.FiveDetails.Height

/-! Recovering a derivative below the first possible cost in the highest mark degree. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}


theorem paid_part (D : ℕ → ℕ) (i : ℕ) (F : R) : cost D (part D i F)=C (part D i F)*X^i := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C b => cases i <;> simp [part,cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    rw [show part D i (F+G)=part D i F+part D i G by simp [part],
      map_add,map_add,hf,hg,add_mul]
  | mul_X G j ih =>
    unfold part at *
    rw [Pairing.cost_mul_p]
    split
    · next h => rw [map_mul,ih,cost_p,map_mul,mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel h]
    simp

theorem part_again (D : ℕ → ℕ) (i : ℕ) (F : R) : part D i (part D i F)=part D i F := by
  rw [part,paid_part,coeff_C_mul_X_pow];simp

def TopLow (a m k n : ℕ) (F : R) :=
  ∀ r t,r+t=m-1 → CostLow (freePrice a k) n (mix a (a-k) r t F)

theorem TopLow.mark (hh : TopLow a m k n F) (hz : freePrice a k (a-k)=0) (hi : i<n) :
    Cross.MarkBound a (a-k) (m-1) (part (freePrice a k) i F) := by
  intro r t hr
  rw [mix,Cross.pd_part (Cross.price_a ..),Cross.pd_part hz]
  exact X_pow_dvd_iff.mp (hh r t hr) i hi

theorem TopLow.band (hh : TopLow a m k n F) (ha : 0<a) (hk : 0<k) (hn : n≤a)
    (hl : Agree ((m-2)*a+1) F 0) (hi : i<n) :
    Cross.Band ((m-2)*a) a (part (freePrice a k) i F) := by
  have h₀ := Cross.controlled_band ha hk (hh.mark (Cross.price_last ha hk _) hi)
    (d:=0) (j:=i) (by rw [Nat.add_zero,show m-1-1=m-2 by omega];exact part_interval _ _ hl)
    (by omega)
  rwa [Nat.add_zero,show m-1-1=m-2 by omega,part_again] at h₀

structure Conditions (a m k n : ℕ) (l h : Multiset RTree) (M : Op) : Prop extends
    Motion a k l h M where
  limit : n≤a
  lower : Agree ((m-2)*a+1) (M (core l h)) 0
  upper : TopLow a m k n (M (core l h))

variable (p : Point g x y q w j) (d₀ : Conditions a m k n l h M)
include p d₀

theorem Conditions.restore (b : Fin m) (he : e≤n) (hs : Small r M x y) (hr : e+k≤w+r)
    (hh : Agree μ (change M x y b) 0) (hu : e≤μ+(m-1)*k) :
    Cross.Tilt a k w e r l h M := by
  have ht := d₀.root_low p b (hs b).1 (show e≤w+r by omega) (fun i _ => hs.cross b i) hr hh hu
  apply d₀.tilt p (by omega) _ hs
  exact p.recover b ht fun i hi =>
    ⟨_,d₀.upper.band g.pos g.positive d₀.limit d₀.lower (hi.trans_le he)⟩

theorem Conditions.precision (hb : joint M x y b=0) (hz : joint M x y z=0) (hbz : b≠z)
    (hh : ∀ i,Agree μ (change M x y i) 0) (hu : n≤μ+(m-1)*k) (hm : n+k≤w+μ)
    (he : e≤n) : Cross.Tilt a k w e (e+k-w) l h M := by
  have hk := g.positive
  have hw := p.order
  have hq := p.above
  induction e with
  | zero =>
    rw [show 0+k-w=0 by omega]
    exact d₀.restore p b he (fun _ => ⟨fun t ht => by omega,fun t ht => by omega⟩)
      (by omega) (hh b) (by omega)
  | succ e ih =>
    apply d₀.restore p b he _ (by omega) (hh b) (by omega)
    by_cases hw : e+1+k≤w
    · rw [show e+1+k-w=0 by omega]
      exact fun _ => ⟨fun t ht => by omega,fun t ht => by omega⟩
    exact Small.of_both (fun i => (hh i).mono (by omega))
      (p.two_zero (ih (by omega)) hb hz hbz (by omega))

end StanleyM3.FiveDetails
