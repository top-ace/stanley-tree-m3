module
public import StanleyM3.FiveDetails.Normalize

/-! Normalization preserves the differences and forces the residual means to high order. -/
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


def row (a k j : ℕ) (x y : Fin m → RTree) (b z : Fin m)
    (L : Fin m → RTree) (i : Fin m) :=
  adjusted a k j x y b z i (slopeAt a j L i)
def sumRow (a k j : ℕ) (x y : Fin m → RTree) (b z i : Fin m) :=
  row a k j x y b z x i+row a k j x y b z y i

theorem row_delta (a k j : ℕ) (x y : Fin m → RTree) (b z i : Fin m) :
    row a k j x y b z x i-row a k j x y b z y i=liftF (jump a j x y i) := by
  rw [row,row,adjusted,adjusted,jump,lift_sub];ring

variable (p : Point g x y q w j)
include p

theorem Point.scaled_left (hbz : b≠z) (i : Fin m) :
    scale k x b z*row a k j x y b z x i=liftF (move (adj a k j x y b z) x i) := by
  rw [p.adj_left,row,p.scaled_value hbz]

theorem Point.scaled_right (hbz : b≠z) (i : Fin m) :
    scale k x b z*row a k j x y b z y i=liftF (move (adj a k j x y b z) y i) := by
  rw [p.adj_right,row,p.scaled_value hbz]

theorem Point.scaled_sum (hbz : b≠z) (i : Fin m) :
    scale k x b z*sumRow a k j x y b z i=liftF (joint (adj a k j x y b z) x y i) := by
  rw [sumRow,mul_add,p.scaled_left hbz,p.scaled_right hbz,joint,lift_add]

theorem Point.clear_pair (hbz : b≠z) :
    sumRow a k j x y b z b=0 ∧ sumRow a k j x y b z z=0 := by
  constructor
  · apply mul_left_cancel₀ (p.scale_ne hbz)
    rw [p.scaled_sum hbz,(p.adj_zero b z).1,mul_zero]
    simp [liftF]
  apply mul_left_cancel₀ (p.scale_ne hbz)
  rw [p.scaled_sum hbz,(p.adj_zero b z).2,mul_zero]
  simp [liftF]

omit p
variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.low_sum (hbz : b≠z) (i : Fin m) :
    X^(2*k-(q-μ)) ∣ sumRow a k j x y b z i := by
  have h₀ := lift_low (v₀.residual hbz i)
  rw [← v₀.scaled_sum hbz] at h₀
  rw [show 2*k-(q-μ)=μ+3*k-q-k by have := v₀.upper;have := v₀.through;omega]
  exact v₀.divide_scale hbz h₀

theorem Variation.low_delta (b z i : Fin m) :
    X^(μ+k) ∣ (row a k j x y b z x i-row a k j x y b z y i)-
      C (Moments.alpha (Gamma.pts k x) i)*commonSeries a k j x y b := by
  rw [row_delta]
  exact v₀.common_series b i

end StanleyM3.FiveDetails
