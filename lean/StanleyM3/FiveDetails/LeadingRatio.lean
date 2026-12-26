module
public import StanleyM3.FiveDetails.Shape

/-! The common nonzero ratio of the first changed coefficients and the normalized residual means. -/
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
def meanRow (a k j : ℕ) (x y : Fin m → RTree) (b z i : Fin m) :=
  C (2:Fr)⁻¹ * sumRow a k j x y b z i
variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.low_mean (hbz : b≠z) (i : Fin m) :
    X^(2*k-(q-μ)) ∣ meanRow a k j x y b z i :=
  dvd_mul_of_dvd_right (v₀.low_sum hbz i) _

theorem Variation.clear_mean (hbz : b≠z) :
    meanRow a k j x y b z b=0 ∧ meanRow a k j x y b z z=0 := by
  simp only [meanRow,(v₀.clear_pair hbz).1,(v₀.clear_pair hbz).2,mul_zero,and_self]

theorem Variation.principal_quotient (i : Fin m) :
    (liftF (Cross.body a k (x i))-liftF (Cross.body a k (y i))).coeff q =
      -(Gamma.remRow k q y i-Gamma.remRow k q x i) := by
  have hq := v₀.before.trans (v₀.clearance g.onepair.2.1)
  have hs := v₀.high.2
  rw [coeff_sub,coeff_liftF,coeff_liftF,Cross.body_low (v₀.left_order i) hq,
    Cross.body_low (v₀.right_order i) hq,Gamma.remRow,Gamma.remRow,Gamma.entry,Gamma.entry,
    ← map_sub _ (layer (Gamma.rem ..) _),← Path.layer_sub,Gamma.rem_diff
      ((v₀.pair_agree i).mono v₀.above),Path.layer_sub,
    Path.truncate_Q _ q (by rw [v₀.right_order];exact hs),
    Path.truncate_Q _ q (by rw [v₀.left_order];exact hs),map_sub,neg_sub]

theorem Variation.ratio : ∃ c : Fr,c≠0 ∧ ∀ i,
    (liftF (slopeAt a j x i)-liftF (slopeAt a j y i)).coeff μ =
      c*(liftF (Cross.body a k (x i))-liftF (Cross.body a k (y i))).coeff q ∧
    (liftF (Cross.body a k (x i))-liftF (Cross.body a k (y i))).coeff q≠0 := by
  obtain ⟨A,hA,ha⟩ := v₀.principal
  obtain ⟨B,hb⟩ := v₀.proportional (n:=μ) (by have := g.positive;omega)
  obtain ⟨b,hh⟩ := v₀.witness
  have hB : B≠0 := by
    intro hz
    exact (lift_ne hh) ((hb b).trans (by rw [hz,mul_zero]))
  refine ⟨-(B/A),neg_ne_zero.mpr (div_ne_zero hB hA),fun i => ?_⟩
  rw [v₀.principal_quotient,← lift_sub,← jump]
  refine ⟨?_,neg_ne_zero.mpr (v₀.diagonal_ne i)⟩
  rw [ha,hb,neg_mul_neg,div_mul_eq_mul_div]
  field_simp

end StanleyM3.FiveDetails
