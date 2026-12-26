module
public import StanleyM3.FiveDetails.RootRule

/-! The exact root identity in the rational function field of the scaling parameter. -/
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
abbrev rational := algebraMap Series (FractionRing Series)
def freeZ (a k : ℕ) := hat (StanleyM3.p (a-k))

theorem divided_sum (L U : Fin m → Series) (hL : ∀ i,L i≠0) :
    rational (∑ i,U i*∏ t ∈ univ.erase i,L t)=
      rational (∏ t,L t)*∑ i,rational (U i)/rational (L i) := by
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  have hn : rational (L i)≠0 := by
    rw [← map_zero rational]
    exact (IsFractionRing.injective Series (FractionRing Series)).ne (hL i)
  rw [← mul_prod_erase _ _ (mem_univ i),map_mul,map_mul]
  field_simp

theorem root_divided (a k j : ℕ) (x y : Fin m → RTree) (b z : Fin m) (Z : Series) (i : Fin m)
    (hL : ∀ t,spacing a k x y Z i t≠0) :
    rational ((directionPoly a k j x y b z Z).eval (peakX a k Z (x i))) =
      rational (row a k j x y b z x i *
        (derivative (productPoly a k x y Z)).eval (peakX a k Z (x i)))+
      rational ((productPoly a k x y Z).eval (peakX a k Z (x i)))*
        ∑ t,rational (row a k j x y b z y t-row a k j x y b z x i)/
          rational (spacing a k x y Z i t) := by
  rw [root_direction,map_add,root_product,map_neg,
    divided_sum (spacing a k x y Z i) (fun t => row a k j x y b z x i-row a k j x y b z y t) hL]
  rw [_root_.neg_mul,← mul_neg,← sum_neg_distrib]
  congr 2
  exact sum_congr rfl fun i _ => by rw [← neg_div,← map_neg,neg_sub]

variable (p : Point g x y q w j)
include p

/-- Equation rootder. The first quotient uses the original, uncorrected
differences. Every denominator is nonzero by spacing_ne. -/
theorem Point.rootder (b z i : Fin m) :
    rational ((directionPoly a k j x y b z (freeZ a k)).eval (peakX a k (freeZ a k) (x i))) =
      rational (row a k j x y b z x i *
        (derivative (productPoly a k x y (freeZ a k))).eval (peakX a k (freeZ a k) (x i))) +
      rational ((productPoly a k x y (freeZ a k)).eval (peakX a k (freeZ a k) (x i))) *
        (rational (liftF (jump a j x y i))/
          rational (liftF (Cross.body a k (x i))-liftF (Cross.body a k (y i))) +
          ∑ t ∈ univ.erase i,rational (row a k j x y b z y t-row a k j x y b z x i)/
            rational (spacing a k x y (freeZ a k) i t)) := by
  rw [root_divided a k j x y b z (freeZ a k) i (p.spacing_ne i),← add_sum_erase _ _ (mem_univ i),
    p.same_spacing,← neg_sub (row a k j x y b z x i),row_delta,
    ← neg_sub (liftF (Cross.body a k (x i))),map_neg,map_neg,neg_div_neg_eq]

end StanleyM3.FiveDetails
