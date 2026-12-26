module
public import StanleyM3.Connected.Evaluation
public import StanleyM3.Connected.Leading
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! The unmarked geometric substitution and its change of variables.
A coefficient in weight i changes by a unit times substitution of a
series of order one. In particular its first nonzero exponent is preserved. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree HFT HFT.High
variable {F : R} {r i v : ℕ}

/-- The outer variable is ξ, the coefficient variable is t. -/
def xi : R →+* ℚ[X][X] := jet.comp wt.toRingHom

theorem xi_p (i : ℕ) : xi (p i) = X * C (X^i) := by
  change jet (wt (p i)) = _
  rw [wt_p,map_mul,jet_C,bar_p,Polynomial.map_X,map_pow,jet_X,map_pow]

theorem coeff_jet (G : R[X]) (v i : ℕ) :
    ((jet G).coeff v).coeff i = (barR (G.coeff i)).coeff v := by
  induction G using Polynomial.induction_on' with
  | add F G h k => rw [map_add,coeff_add,coeff_add,h,k,coeff_add,map_add,coeff_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,jet_C,map_pow,jet_X,← map_pow,coeff_mul_C,
      coeff_map,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp

theorem coeff_xi (F : R) (v i : ℕ) :
    ((xi F).coeff v).coeff i = (barR (layer F i)).coeff v :=
  coeff_jet (wt F) v i

theorem pull_X_low (f : ℚ[X]) (v : ℕ) :
    XLow f v ↔ (v:ℕ∞) ≤ (pull PowerSeries.X f).order := by
  rw [PowerSeries.nat_le_order_iff,pull,coe_eval₂RingHom,eval₂_C_X_eq_coe]
  simp only [coeff_coe]
  rfl

/-- Formal parameter ξ=z/(1-z) in the ring of boundary series. -/
def parameter : Ser := PowerSeries.X * (1-PowerSeries.X : Ser).invOfUnit 1

theorem parameter_mul : parameter * (1-PowerSeries.X) = PowerSeries.X := by
  rw [parameter,mul_assoc,PowerSeries.invOfUnit_mul _ _ (by simp),mul_one]

theorem parameter_order : parameter.order = ((1:ℕ):ℕ∞) := by
  have h := congrArg PowerSeries.order parameter_mul
  have hu : IsUnit (1-PowerSeries.X : Ser) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  rwa [PowerSeries.order_mul,PowerSeries.order_zero_of_isUnit hu,add_zero,
    PowerSeries.order_X,← Nat.cast_one (R := ℕ∞)] at h

theorem geo_layer_order (hF : cut r F = F) (i : ℕ) :
    (pull PowerSeries.X (geo (layer F i))).order =
      (pull parameter (barR (layer F i))).order := by
  have h : pull PowerSeries.X (geo (layer F i)) =
      pull parameter (barR (layer F i)) * (1-PowerSeries.X)^i :=
    geo_layer PowerSeries.C hF i parameter_mul rfl
  have hu : IsUnit (1-PowerSeries.X : Ser) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  rw [h,PowerSeries.order_mul,PowerSeries.order_zero_of_isUnit (hu.pow _),add_zero]

theorem geo_layer_low (hF : cut r F = F) (hi : XLow (barR (layer F i)) v) :
    XLow (geo (layer F i)) v := by
  rw [pull_X_low,geo_layer_order hF]
  simpa only [one_mul] using pull_order_ge parameter_order hi

theorem geo_layer_hit (hF : cut r F = F) (hi : XLow (barR (layer F i)) v)
    (hh : (barR (layer F i)).coeff v ≠ 0) :
    (geo (layer F i)).coeff v ≠ 0 := by
  have h := pull_order parameter_order (by decide) hi hh
  rw [← geo_layer_order hF,one_mul,PowerSeries.order_eq_nat,pull,coe_eval₂RingHom,
    eval₂_C_X_eq_coe,coeff_coe] at h
  exact h.1

theorem xi_low (h : X^v ∣ xi F) (i : ℕ) : XLow (barR (layer F i)) v := by
  intro j hj
  rw [← coeff_xi,X_pow_dvd_iff.mp h j hj,coeff_zero]

theorem xi_geo_zero (hF : cut r F = F) (h : X^v ∣ xi F) (i : ℕ)
    (hz : ((xi F).coeff v).coeff i = 0) :
    (geo (layer F i)).coeff v = 0 := by
  have hl : XLow (barR (layer F i)) (v+1) := by
    intro j hj
    rcases (show j ≤ v from by omega).eq_or_lt with e|e
    · rw [e,← coeff_xi,hz]
    exact xi_low h i j e
  exact geo_layer_low hF hl v (Nat.lt_succ_self _)

end StanleyM3.Connected

