module
public import StanleyM3.Obstruction.AtPair

/-! The two nonzero moments of the last-column alternatives and the
corresponding pure monomials in the upper root value. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate
open Moments (alpha weighted_power)
variable {g : Candidates} {A β γ : ℚ}

def Candidates.columnMoment (g : Candidates) (j : ℕ) :=
  ∑ i, (g.leftLast i ^ j - g.rightLast i ^ j) * g.b i ^ (g.m-j)

theorem Skew.second (h : Skew g A β γ) (hb : β ≠ 0) : g.columnMoment 2 ≠ 0 := by
  have hm := g.three
  have he (i : Fin g.m) :
      (g.leftLast i ^ 2 - g.rightLast i ^ 2) * g.b i ^ (g.m-2) =
        4*γ*A * (alpha g.b i * g.b i ^ (g.m-2)) +
        4*γ*β * (alpha g.b i * g.b i ^ (g.m-1)) := by
    rw [(h.form i).1,(h.form i).2,show g.m-1=g.m-2+1 by omega,pow_succ]
    ring
  rw [Candidates.columnMoment,sum_congr rfl (fun i _ => he i),sum_add_distrib,← mul_sum,← mul_sum,
    weighted_power g.b_inj (show g.m-2 < g.m by omega),ite_eq_right (by omega),
    weighted_power g.b_inj (show g.m-1 < g.m by omega),ite_eq_left rfl,mul_zero,zero_add,mul_one]
  exact mul_ne_zero (mul_ne_zero (by norm_num) h.nonzero) hb

theorem Skew.third (h : Skew g A 0 γ) : g.columnMoment 3 ≠ 0 := by
  have hm := g.three
  have he (i : Fin g.m) :
      (g.leftLast i ^ 3 - g.rightLast i ^ 3) * g.b i ^ (g.m-3) =
        6*A^2*γ * (alpha g.b i * g.b i ^ (g.m-3)) +
        2*γ^3 * (alpha g.b i^3 * g.b i ^ (g.m-3)) := by
    rw [(h.form i).1,(h.form i).2]
    ring
  obtain ⟨Q,hQ⟩ := h.polygon
  have hp : 2*1+1+(g.m-3) = g.m := by omega
  have hh := Moments.odd_moment hQ.inj hQ.degree hQ.values hp.le
  rw [ite_eq_left hp,pow_one] at hh
  rw [Candidates.columnMoment,sum_congr rfl (fun i _ => he i),sum_add_distrib,← mul_sum,← mul_sum,
    weighted_power g.b_inj (show g.m-3 < g.m by omega),ite_eq_right (by omega),hh,mul_zero,zero_add]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h.nonzero)) hQ.top_ne

theorem coeff_affine_ring {K : Type} [CommRing K] (a b : K) {k n : ℕ} (hk : k ≤ n) :
    ((C a * X + C b)^n).coeff k = a^k * b^(n-k) * (n.choose k : K) := by
  have he (j : ℕ) :
      (C a * X)^j * C b^(n-j) * (n.choose j : K[X]) =
        C (a^j * b^(n-j) * (n.choose j : K)) * X^j := by
    rw [map_mul,map_mul,map_pow,map_pow,C_eq_natCast,mul_pow]
    ring
  rw [add_pow,finsetSum_coeff]
  simp_rw [he,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega)),ite_eq_left rfl]
  exact fun j _ hj => ite_eq_right (Ne.symm hj)

namespace Candidates.Run
variable (u : g.Run g.lastCost) {j : ℕ}

theorem pair_root_power (σ : Bool) (i : Fin g.m) (hj : j ≤ g.m) :
    ((atPair u.w (g.roots σ i))^g.m).coeff j =
      C ((-1:ℚ)^g.m * (g.m.choose j : ℚ) * (g.last σ i ^ j * g.b i ^ (g.m-j))) *
        X^(g.m-j) := by
  rw [Candidates.roots,map_neg,show -atPair u.w (g.f σ i) =
    C (-1:ℚ[X]) * atPair u.w (g.f σ i) by rw [map_neg,map_one]; ring,u.pair_f,mul_pow,← map_pow,
    coeff_C_mul,coeff_affine_ring _ _ hj,mul_pow]
  simp only [map_mul,map_pow,map_neg,map_one,map_natCast]
  ring

theorem pair_power_diff (hj : j ≤ g.m) :
    (atPair u.w (g.pdiff g.m)).coeff j =
      C ((-1:ℚ)^g.m * (g.m.choose j : ℚ) * g.columnMoment j) * X^(g.m-j) := by
  rw [Candidates.pdiff,Moments.power,Moments.power,map_sub,map_sum,map_sum,coeff_sub,
    finsetSum_coeff,finsetSum_coeff,← sum_sub_distrib,Candidates.columnMoment,
    mul_sum,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [map_pow,map_pow,u.pair_root_power _ _ hj,u.pair_root_power _ _ hj,← sub_mul,← map_sub]
  congr 2
  change _ * (g.leftLast i^j * _) - _ * (g.rightLast i^j * _) = _
  ring

theorem pair_pure (ht : u.t = g.m) (hj : j ≤ g.m) (hc : g.columnMoment j ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ (atPair u.w u.S).coeff j = C c * X^(g.m-j) := by
  let a := (-1:ℚ)^g.m * (g.m.choose j : ℚ) * g.columnMoment j
  have hm : (g.m:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := g.three; omega)
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne')) hc
  refine ⟨a / -(g.m:ℚ),div_ne_zero ha (neg_ne_zero.mpr hm),?_⟩
  have hh := u.pair_power_diff hj
  have he : g.pdiff g.m = -(g.m:R)*u.S := topPower ht
  have hh' : -(g.m:ℚ[X][Y])*atPair u.w u.S = -((g.m:ℚ[X][Y])*atPair u.w u.S) := by ring
  rw [he,map_mul,map_neg,map_natCast,hh',coeff_neg,coeff_natCast_mul] at hh
  apply mul_left_cancel₀ (C_ne_zero.mpr (neg_ne_zero.mpr hm))
  rw [← mul_assoc (C _),← map_mul,mul_div_cancel₀ _ (neg_ne_zero.mpr hm),map_neg,map_natCast]
  linear_combination hh

end Candidates.Run
end StanleyM3.Obstruction
