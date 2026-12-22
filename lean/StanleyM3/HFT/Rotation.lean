module
public import StanleyM3.HFT.FirstCorrection

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}

def Correction (K : Type) [Field K] [Algebra K E] (w : Valuation E Γ) (t u : E) (r : ℕ) :=
  ∃ (c b : K) (l : ℕ), b ≠ 0 ∧ 0 < l ∧ 2*l < r ∧
    w ((u-algebraMap K E c)*t^l-algebraMap K E b) < 1

theorem correction_size (hw : Place.Base K w) (ht : 1 < w t) {c b : K}
    (hb : b ≠ 0) (hp : 0 < p) (he : w ((u-algebraMap K E c)*t^p-algebraMap K E b) < 1) :
    w (u-algebraMap K E c) * w t^p = 1 ∧ w (u-algebraMap K E c) < 1 := by
  have hv := (near_value (he.trans_eq (hw.eq hb).symm)).trans (hw.eq hb)
  rw [map_mul,map_pow] at hv
  refine ⟨hv,lt_of_not_ge fun h => ?_⟩
  exact (one_lt_pow₀ ht hp.ne').not_ge ((le_mul_of_one_le_left zero_le h).trans_eq hv)

theorem rotation [CharZero K] (hw : Place.Base K w) (hc : Cyclotomic K) (ht : 1 < w t)
    (hζ : IsPrimitiveRoot z r) (hy : w (y-z*t) < w t)
    (h : Correction K w t u r) (h' : Correction K w y u r) : False := by
  obtain ⟨c,b,i,hb,hi,hir,he⟩ := h
  obtain ⟨c',b',i',hb',hi',_,he'⟩ := h'
  have hr : 0 < r := by omega
  have hz := power_unit hr hζ.pow_eq_one w
  have hzt : w (z*t) = w t := by rw [map_mul,hz,one_mul]
  have hv := (near_value (hy.trans_eq hzt.symm)).trans hzt
  obtain ⟨h₁,h₂⟩ := correction_size hw ht hb hi he
  obtain ⟨h₃,h₄⟩ := correction_size hw (ht.trans_eq hv.symm) hb' hi' he'
  have hcc : c = c' := by
    by_contra hne
    rw [w.map_sub_swap] at h₂
    have e := near_chain h₂ h₄
    rw [← map_sub,hw.eq (sub_ne_zero.mpr hne)] at e
    exact lt_irrefl _ e
  subst c'
  rw [hv] at h₃
  have hn : 0 < w (u-algebraMap K E c) := pos_of_mul_pos_left (h₁.symm ▸ zero_lt_one) zero_le
  have hii := (pow_right_strictMono₀ ht).injective (mul_left_cancel₀ hn.ne' (h₁.trans h₃.symm))
  subst i'
  have e₁ := near_pow (hy.trans_eq hzt.symm) i
  rw [hzt,mul_pow] at e₁
  have e₂ : w ((u-algebraMap K E c)*y^i-z^i*((u-algebraMap K E c)*t^i)) < 1 := by
    rw [mul_left_comm (z^i),← mul_sub,map_mul,← h₁]
    exact mul_lt_mul_of_pos_left e₁ hn
  have e₃ := near_scale (show w (z^i) = 1 by rw [map_pow,hz,one_pow]) he
  rw [w.map_sub_swap] at he'
  have e := near_chain he' (near_chain e₂ e₃)
  have hza : IsAlgebraic K z := IsAlgebraic.of_pow hr (by rw [hζ.pow_eq_one]; exact isAlgebraic_one)
  have heq : algebraMap K E b' = z^i * algebraMap K E b := by
    by_contra hne
    rw [unit_alg hw ((isAlgebraic_algebraMap _).sub ((hza.pow _).mul (isAlgebraic_algebraMap _)))
      (sub_ne_zero.mpr hne)] at e
    exact lt_irrefl _ e
  have eq : z^i = algebraMap K E (b'/b) := by
    rw [map_div₀,heq,mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hb)]
  exact hir.not_ge (Nat.le_of_dvd (by omega) (pure_power hc hr hζ eq))

end StanleyM3.HFT.Low
