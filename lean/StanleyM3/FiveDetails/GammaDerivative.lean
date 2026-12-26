module
public import StanleyM3.FiveDetails.Formula

/-! Derivative at the genuine roots, including an explicit evaluation on fractions with fixed denominator. -/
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


/-- Evaluation on the subring of fractions having an x-independent denominator. -/
def MinusOne (a : ℕ) (T value : Fr) : Prop :=
  ∃ A B : R, B≠0 ∧ pderiv a B=0 ∧ emb A=emb B*T ∧
    emb (subst a (-1) A)=emb B*value

theorem MinusOne.unique {T v₁ v₂ : Fr} (hh : MinusOne a T v₁) (he : MinusOne a T v₂) :
    v₁=v₂ := by
  obtain ⟨A,B,hB,hx,hT,hv⟩ := hh
  obtain ⟨E,F,hF,hx',hT',hv'⟩ := he
  have hp : A*F=E*B := by
    apply Pairing.emb_injective
    rw [map_mul,map_mul,hT,hT'];ring
  have ht := congrArg emb (congrArg (subst a (-1)) hp)
  simp only [map_mul,HighCol.fixed hx',HighCol.fixed hx,hv,hv'] at ht
  apply mul_left_cancel₀ (mul_ne_zero (Pairing.emb_ne hB) (Pairing.emb_ne hF))
  linear_combination ht

theorem MinusOne.ne {T v₁ : Fr} (hh : MinusOne a T v₁) (hv : v₁≠0) : T≠0 := by
  rintro rfl
  exact hv (hh.unique ⟨0,1,one_ne_zero,MvPolynomial.pderiv_one ..,by simp,by simp⟩)

variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.direction_low (hbz : b≠z) :
    X^(μ+(m-1)*k) ∣ direction a k j x y b z := by
  have hh := transport_low (v₀.precision hbz).cost (offset a k x b)
  rw [← show coord a k x b=transport a k (offset a k x b) from rfl,← v₀.scaled_direction hbz] at hh
  simpa using v₀.divide_scale hbz hh

theorem Variation.root_value (hbz : b≠z) (i : Fin m) :
    MinusOne a ((direction a k j x y b z).coeff (μ+(m-1)*k))
      (emb ((1+StanleyM3.p (a-k))^(m-1)*eps k j μ a x y i)) := by
  refine ⟨part (freePrice a k) (μ+(m-1)*k+k)
    (subst a (shift a k (offset a k x b)) (adj a k j x y b z (core l h))),
    den k x b z,v₀.den_ne hbz,(v₀.den_fixed b z).1,?_,?_⟩
  · rw [← transport_coeff,← scale_coeff, v₀.scaled_direction hbz];rfl
  rw [v₀.shift_eval b (v₀.precision hbz).cost,v₀.corrected_value hbz i,map_mul]

theorem Variation.direction_ne (hbz : b≠z) :
    (direction a k j x y b z).coeff (μ+(m-1)*k)≠0 :=
  (v₀.root_value hbz b).ne (Pairing.emb_ne
    (mul_ne_zero (pow_ne_zero _ (one_plus_ne (a-k))) (v₀.epsilon_ne b)))

/-- Lemma gamder. The first two indices may be any distinct pair.
The correction columns are [intercept] and [incline]. -/
theorem Variation.gamder (hbz : b≠z) :
    (∃ Z : Fr[X],coord a k x b (fixedZ a k x b (core l h))=X^k*Z ∧
      direction a k j x y b z = coord a k x b (pderiv (a-j) (core l h))-
        intercept a k j x y b z * coord a k x b (pderiv a (core l h))-
        incline a k j x y b z * Z) ∧
    (sumRow a k j x y b z b=0 ∧ sumRow a k j x y b z z=0) ∧
    X^(μ+(m-1)*k) ∣ direction a k j x y b z ∧
    (direction a k j x y b z).coeff (μ+(m-1)*k)≠0 ∧
    (∃ ε : R, ε≠0 ∧ MinusOne a ((direction a k j x y b z).coeff (μ+(m-1)*k))
      (emb ((1+StanleyM3.p (a-k))^(m-1)*ε))) ∧
    (∃ J₀ : Fr[X], X^μ ∣ J₀ ∧ J₀.coeff μ≠0 ∧
      ∀ i,X^(μ+k) ∣ (row a k j x y b z x i-row a k j x y b z y i)-
        C (Moments.alpha (Gamma.pts k x) i)*J₀) ∧
    (∀ i,X^(2*k-(q-μ)) ∣ sumRow a k j x y b z i) ∧
    (∀ i,Starts μ (jump a j x y i)) := by
  obtain ⟨Z,hZ⟩ := v₀.paid_z b
  exact ⟨⟨Z,hZ,v₀.formula hbz Z hZ⟩,v₀.clear_pair hbz,v₀.direction_low hbz,
    v₀.direction_ne hbz,⟨_,v₀.epsilon_ne b,v₀.root_value hbz b⟩,
    ⟨_,(v₀.common_order b).1,(v₀.common_order b).2,v₀.low_delta b z⟩,
    v₀.low_sum hbz,v₀.all_start⟩

end StanleyM3.FiveDetails
