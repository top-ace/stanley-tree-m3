module
public import StanleyM3.FiveDetails.Adjust

/-! Order estimates for correction by an interpolated affine column. -/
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

theorem Point.den_low (b z : Fin m) : CostLow (freePrice a k) k (den k x b z) :=
  Cross.cost_inactive (p.den_fixed b z).1 (p.den_fixed b z).2
    (Pairing.weight_pure (p.den_pure b z)).low

theorem Point.partial_low (i : ℕ) (hi : i≤a) :
    Agree ((m-2)*a+1) (pderiv i (core l h)) 0 := by
  have hm := p.many
  have he : (m-2)*a+a=(m-1)*a := by rw [← Nat.succ_mul,show (m-2).succ=m-1 by omega]
  have hh := (agree_sub.mpr g.original).pd i
  rw [map_zero] at hh
  exact hh.mono (by omega)

theorem Point.adj_lower (b z : Fin m) :
    Agree ((m-2)*a+1) (adj a k j x y b z (core l h)) 0 := by
  rw [adj_apply]
  have ha := p.partial_low a le_rfl
  have hx := p.partial_low (a-j) (by omega)
  have hz := p.partial_low (a-k) (by omega)
  have h₁ := (hx.vanish_right (den k x b z)).sub
    ((ha.vanish_right (both a j x y b)).vanish_right (gap k x b z))
  have h₂ := hz.sub (ha.vanish_right (slopeAt a k x b))
  rw [sub_self] at h₂
  simpa using h₁.sub (h₂.vanish_right (both a j x y z-both a j x y b))

theorem Point.adj_highest (b z : Fin m) (ht : r+t=m-1) :
    mix a (a-k) r t (adj a k j x y b z (core l h)) =
    den k x b z * mix a (a-k) r t (pderiv (a-j) (core l h)) := by
  rw [(p.adjust b z).highest p ht,p.adj_change,pencil_linear,coeff_C_mul,p.raw_highest ht,
    mul_smul_comm]

omit p
variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.bounded : μ+(m-1)*k≤w := by
  have := v₀.upper;have := v₀.through;have := v₀.order;omega

theorem Variation.adj_conditions (b z : Fin m) :
    Conditions a m k (μ+(m-1)*k+k) l h (adj a k j x y b z) := by
  refine ⟨v₀.adjust b z,by have := v₀.top;have := v₀.bounded;omega,v₀.adj_lower b z,?_⟩
  intro r t ht
  rw [v₀.adj_highest b z ht,mul_comm (den k x b z)]
  exact (v₀.top_cost ht).mul (v₀.den_low b z)

theorem Variation.changed (b z i : Fin m) :
    Agree (μ+k) (change (adj a k j x y b z) x y i) 0 := by
  simp only [v₀.adj_change,mul_comm (den k x b z)]
  exact (v₀.least i).vanish_mul (Pairing.weight_pure (v₀.den_pure b z)).low

theorem Variation.precision (hbz : b≠z) :
    Cross.Tilt a k w (μ+(m-1)*k+k) (μ+(m-1)*k+k+k-w) l h (adj a k j x y b z) := by
  have hw := v₀.order
  have hh := v₀.above
  exact (v₀.adj_conditions b z).precision v₀.toPoint (v₀.adj_zero b z).1 (v₀.adj_zero b z).2
    hbz (v₀.changed b z) (by omega) (by omega) le_rfl

theorem Variation.residual (hbz : b≠z) (i : Fin m) :
    Agree (μ+3*k-q) (joint (adj a k j x y b z) x y i) 0 := by
  by_cases hh : μ+3*k≤q
  · rw [Nat.sub_eq_zero_of_le hh];exact fun _ h => by omega
  exact v₀.two_zero (v₀.precision hbz) (v₀.adj_zero b z).1 (v₀.adj_zero b z).2 hbz
    (by have := v₀.order;omega) i

theorem Variation.improved (hbz : b≠z) :
    Small (μ+2*k+1-q) (adj a k j x y b z) x y := by
  have hh := v₀.above
  have hk := g.positive
  exact Small.of_both (fun i => (v₀.changed b z i).mono (by omega))
    (fun i => (v₀.residual hbz i).mono (by omega))

theorem Variation.dual (hbz : b≠z) : Dual (μ+(m-1)*k) (nodes k x) (jump a j x y) := by
  have hh := v₀.translate (v₀.variations (v₀.precision hbz))
  rw [v₀.adj_change] at hh
  simp_rw [mul_comm (den k x b z)] at hh
  exact hh.cancel (v₀.den_start hbz)

end StanleyM3.FiveDetails
