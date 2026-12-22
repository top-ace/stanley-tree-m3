module
public import StanleyM3.HFT.Reverse

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

/-- t times the divided difference at the two parameters. -/
def sec (t y a b : E) := (b-a)*t/(y-t)

theorem sec_mul (t y a b u z : E) :
    sec t y (a*u) (b*z) = sec t y a b * u + b * sec t y u z := by
  unfold sec
  ring

theorem sec_pow (hw : Place.Base K w) (ht : 1 < w t) (hy : w (y-t) < w t) (hn : y ≠ t) (i : ℕ) :
    w (sec t y (t^i) (y^i) - (i:E)*t^i) < w t^i := by
  have hp := zero_lt_one.trans ht
  induction i with
  | zero => simp [sec]
  | succ i ih =>
    have hv : w ((i:E)*t^i) ≤ w t^i := by
      rw [map_mul,map_pow]
      exact mul_le_of_le_one_left zero_le (by simpa using hw (i : K))
    have h₁ := approx_mul (pow_pos hp i) hp hv le_rfl ih (by rw [sub_self,map_zero]; exact hp : w (t-t) < w t)
    have h₃ := approx_mul (pow_pos hp i) hp (map_pow w t i).le le_rfl (near_pow hy i)
      (by rw [sub_self,map_zero]; exact hp : w (t-t) < w t)
    have hs : sec t y t y = t := by unfold sec; rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]
    rw [pow_succ,pow_succ,pow_succ,sec_mul,hs,Nat.cast_succ,add_mul,one_mul,← mul_assoc,
      add_sub_add_comm]
    exact (w.map_add _ _).trans_lt (max_lt h₁ h₃)

theorem sec_lead (hw : Place.Base K w) (ht : 1 < w t) (hy : w (y-t) < w t) (hn : y ≠ t)
    {F : K[X]} (hd : F.natDegree ≤ n) :
    w (sec t y (aeval t F) (aeval y F) -
      (n:E)*algebraMap K E (F.coeff n)*t^n) < w t^n := by
  let g := fun i => algebraMap K E (F.coeff i)
  have hp := zero_lt_one.trans ht
  have hv (i : ℕ) : w ((i:E)*t^i) ≤ w t^i := by
    rw [map_mul,map_pow]
    exact mul_le_of_le_one_left zero_le (by simpa using hw (i : K))
  have he (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      w (g i * sec t y (t^i) (y^i) - if i = n then (n:E)*g n*t^n else 0) < w t^n := by
    have hh := sec_pow hw ht hy hn i
    split
    · next h =>
      subst i
      rw [mul_comm (n:E),mul_assoc,← mul_sub,map_mul]
      exact (mul_le_of_le_one_left zero_le (hw _)).trans_lt hh
    next h =>
      rw [sub_zero,map_mul]
      apply lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hw _))
      apply lt_of_le_of_lt _ (pow_lt_pow_right₀ ht (by simp at hi; omega : i < n))
      rw [← sub_add_cancel (sec t y (t^i) (y^i)) ((i:E)*t^i)]
      exact (w.map_add _ _).trans (max_le hh.le (hv _))
  have h := w.map_sum_lt (pow_pos hp n).ne' he
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq'] at h
  simp only [Finset.mem_range,Nat.lt_succ_self,↓reduceIte] at h
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd),aeval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp only [sec,Algebra.smul_def,← Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_div,g,
    ← mul_sub, mul_assoc,mul_div_assoc] at h ⊢
  exact h


theorem sec_value (hw : Place.Base K w) (_ht : 1 < w t) (hn : y ≠ t)
    (ha : IsAlgebraic K a) (hne : a ≠ 0)
    (h : w (sec t y b z - a*t^n) < w t^n) : w (z-b)*w t = w t^n*w (y-t) := by
  have hv : w (a*t^n) = w t^n := by rw [map_mul,map_pow,unit_alg hw ha hne,one_mul]
  have h₁ := (near_value (h.trans_eq hv.symm)).trans hv
  rw [sec,map_div₀,map_mul] at h₁
  exact (div_eq_iff (w.pos_iff.mpr (sub_ne_zero.mpr hn)).ne').mp h₁

end StanleyM3.HFT.Low
