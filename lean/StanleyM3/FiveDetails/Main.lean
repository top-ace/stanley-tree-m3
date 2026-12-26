module
public import StanleyM3.FiveDetails.TopDegree

/-!
# Independent results for the shared upper path

The shifted free mark is the original variable p a, the second free
mark is p (a-k), and X in Fr[X] records the weight paid by all other
variables. The shift is made in R before passing to the fraction field.

* gammalead records the leading polynomial and clearance.
* gamder records the corrected derivative and both moment comparisons.
* room_variation and room give the gap and the two numerical bounds.
* extend gives affinity on the next interval, without assuming agreement
  at any intermediate position.
-/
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
variable (f : Frame g x y q w)
include f

/-- Equation gammalead in the shifted mark, with clearance for every common segment. -/
theorem gammalead (b : Fin m) :
    X^w ∣ coord a k x b (core l h) ∧
    (coord a k x b (core l h)).coeff w=emb (homogeneousTop a k (m-1) (leading q k x y b)) ∧
    leading q k x y b≠0 ∧ w≤a-k-1 ∧ (∀ d,Segment g d → w≤a-d-1) := by
  let p : Point g x y q w q := ⟨f,f.above,le_rfl⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := p.gamma_lead b
  exact ⟨h₁,h₂,h₃,h₄,fun d hs => by have := f.clearance hs;omega⟩

/-- Lemma gamder, starting only from a within-pair change. Here X is
the scaling parameter t. The shifted free mark is p a. -/
theorem gamder (hj : k<j) (hq : j≤q) (hh : ∃ i,Path.E (x i) j≠Path.E (y i) j) (hbz : b≠z) :
    ∃ μ : ℕ,Variation g x y q w j μ ∧ 1≤μ ∧ μ≤j ∧
    (∃ Z : Fr[X],coord a k x b (fixedZ a k x b (core l h))=X^k*Z ∧
      direction a k j x y b z = coord a k x b (pderiv (a-j) (core l h))-
        intercept a k j x y b z * coord a k x b (pderiv a (core l h))-
        incline a k j x y b z * Z) ∧
    (meanRow a k j x y b z b=0 ∧ meanRow a k j x y b z z=0) ∧
    X^(μ+(m-1)*k) ∣ direction a k j x y b z ∧
    (direction a k j x y b z).coeff (μ+(m-1)*k)≠0 ∧
    (∃ ε : R,ε≠0 ∧ pderiv a ε=0 ∧ pderiv (a-k) ε=0 ∧
      MinusOne a ((direction a k j x y b z).coeff (μ+(m-1)*k))
        (emb ((1+StanleyM3.p (a-k))^(m-1)*ε))) ∧
    (∃ J₀ : Fr[X], X^μ ∣ J₀ ∧ J₀.coeff μ≠0 ∧
      ∀ i,X^(μ+k) ∣ (row a k j x y b z x i-row a k j x y b z y i)-
        C (Moments.alpha (Gamma.pts k x) i)*J₀) ∧
    (∀ i,X^(2*k-(q-μ)) ∣ meanRow a k j x y b z i) ∧
    (∀ i,Starts μ (jump a j x y i)) := by
  let p : Point g x y q w j := ⟨f,hj,hq⟩
  obtain ⟨i,hi⟩ := hh
  rw [Path.E_eq (p.left_order i),Path.E_eq (p.right_order i)] at hi
  obtain ⟨μ,v₀⟩ := p.variation ⟨i,sub_ne_zero.mpr hi⟩
  obtain ⟨h₁,_,h₂,h₃,_,h₄,_,h₅⟩ := v₀.gamder hbz
  obtain ⟨hx,hz⟩ := v₀.fixed_eps b
  exact ⟨μ,v₀,v₀.pos,v₀.upper,h₁,v₀.clear_mean hbz,h₂,h₃,
    ⟨_,v₀.epsilon_ne b,hx,hz,v₀.root_value hbz b⟩,h₄,v₀.low_mean hbz,h₅⟩

/-- Proposition room for a column known to vary. -/
theorem room_variation (hj : k<j) (hq : j≤q)
    (hh : ∃ i,Path.E (x i) j≠Path.E (y i) j) :
    ∃ μ : ℕ,Variation g x y q w j μ ∧ (m-1)*k+k+1≤j-μ := by
  let p : Point g x y q w j := ⟨f,hj,hq⟩
  obtain ⟨i,hi⟩ := hh
  rw [Path.E_eq (p.left_order i),Path.E_eq (p.right_order i)] at hi
  obtain ⟨μ,v₀⟩ := p.variation ⟨i,sub_ne_zero.mpr hi⟩
  exact ⟨μ,v₀,v₀.room⟩

/-- Polynomial form of affinity. All coefficients are affine with the
same two interpolating series on both sets of branches. -/
theorem extend_series (sg : Segment g d) (hk : k≤d) (he : d+k≤m*k+1)
    (hj : d<j) (hu : j≤d+k) :
    ∃ f₀ f₁ : Fr[X],∀ t ∈ l+h,liftF (Path.E t j)=f₀+f₁*C (emb (label k t)) := by
  have hw := f.clearance sg
  have hp : Point g x y q w j := ⟨f,by omega,by have := room_q f;omega⟩
  exact hp.paired_affine (by omega) (fun i => sub_eq_zero.mpr (paired_until f (hu.trans he) i))

/-- Lemma extend in its original form. -/
theorem extend (sg : Segment g d) (hk : k≤d) (he : d+k≤(m-2)*k)
    (hj : d<j) (hu : j≤d+k) (n : ℕ) :
    Gamma.LinearRows (l+h) k (fun t => layer (Path.E t j) n) := by
  have hm := Nat.mul_le_mul_right k (show m-2≤m by omega)
  obtain ⟨f₀,f₁,hf⟩ := extend_series f sg hk (by omega) hj hu
  refine ⟨f₀.coeff n,f₁.coeff n,fun t ht => ?_⟩
  rw [← coeff_liftF,hf t ht,coeff_add,coeff_mul_C]

end StanleyM3.FiveDetails
