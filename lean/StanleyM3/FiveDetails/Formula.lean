module
public import StanleyM3.FiveDetails.Derivative

/-! Equality with the original derivative corrected at fixed shifted mark. -/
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
variable (p : Point g x y q w j)
include p

theorem Point.coord_den (b z : Fin m) : coord a k x b (den k x b z)=scale k x b z := by
  rw [coord,transport_constant (p.den_fixed b z).1 (p.den_fixed b z).2,
    lift_homogeneous (p.den_pure b z)];rfl

theorem Point.coord_gap (b z : Fin m) :
    coord a k x b (gap k x b z)=hat (gap k x b z)*X^k := by
  rw [coord,transport_constant (p.gap_fixed b z).1 (p.gap_fixed b z).2]
  exact lift_homogeneous (p.node_pure z b)

theorem Point.coord_node (b i : Fin m) :
    coord a k x b (nodes k x i)=hat (nodes k x i)*X^k := by
  rw [coord,transport_constant (p.node_fixed i).1 (p.node_fixed i).2]
  exact lift_homogeneous (layer_pure ..)

theorem Point.coord_both (b i : Fin m) :
    coord a k x b (both a j x y i)=liftF (both a j x y i) :=
  transport_constant (p.both_fixed i).1 (p.both_fixed i).2 _

theorem Point.scaled_incline (hbz : b≠z) :
    hat (den k x b z)*incline a k j x y b z=liftF (both a j x y z-both a j x y b) := by
  rw [incline,hat,← mul_assoc,← map_mul,mul_inv_cancel₀ (Pairing.emb_ne (p.den_ne hbz)),map_one,
    one_mul]

theorem Point.scaled_intercept (hbz : b≠z) :
    hat (den k x b z)*intercept a k j x y b z=
    hat (gap k x b z)*liftF (both a j x y b)-
      liftF (both a j x y z-both a j x y b)*hat (nodes k x b) := by
  have ht := p.scaled_line hbz b
  rw [line,mul_add,← mul_assoc,p.scaled_incline hbz,
    show gap k x b b=0 from sub_self _,show hat 0=0 by simp [hat],mul_zero,add_zero] at ht
  exact eq_sub_of_add_eq ht

theorem Point.formula (hbz : b≠z) (Z : Fr[X])
    (hZ : coord a k x b (fixedZ a k x b (core l h))=X^k*Z) :
    direction a k j x y b z=
      coord a k x b (pderiv (a-j) (core l h))-
      intercept a k j x y b z * coord a k x b (pderiv a (core l h))-
      incline a k j x y b z * Z := by
  have he : slopeAt a k x b=offset a k x b+nodes k x b := by rw [offset,sub_add_cancel]
  rw [fixedZ,map_sub,map_mul] at hZ
  apply mul_left_cancel₀ (p.scale_ne hbz)
  rw [p.scaled_direction hbz,adj_apply,he,map_sub,map_sub,map_mul,map_mul,map_mul,map_mul,
    map_sub,map_sub,map_mul,map_add,p.coord_den,p.coord_gap,p.coord_node,p.coord_both,
    p.coord_both,← lift_sub,scale]
  have hc := p.scaled_intercept hbz
  have hd := p.scaled_incline hbz
  linear_combination
    -liftF (both a j x y z-both a j x y b) * hZ +
    (X^k * coord a k x b (pderiv a (core l h))) * hc + (X^k * Z) * hd

end StanleyM3.FiveDetails
