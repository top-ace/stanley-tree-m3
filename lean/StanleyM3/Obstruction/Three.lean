module
public import StanleyM3.Obstruction.ThreeForms

/-! The case N=3. The central cut is 1 or 2. In the second case the
difference at that index is a multiple of (y−1)². In the first case
the linear coefficient vanishes at all earlier indices. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] [CharZero K] {p : Data K} {j : ℕ}

theorem Separated.three_next (h : Separated p) (hn : p.n = 1) :
    p.R (p.b+2) = p.S (p.b+2) := by
  have he : p.b+p.n+2 ≤ p.b+2+1 := by omega
  apply h.cut_full (h.degree_S_at he) (h.degree_R_at he)
  by_contra! hc
  have hz := h.low_coeff h.epsilon (i := 1) (j := p.b+2) (by omega)
  have ht := h.R_next (by omega)
  rw [hn,h.three_top hn] at ht
  change (p.R (p.b+2)).coeff 1 = _ at ht
  rw [hz] at ht
  push_cast at ht
  apply h.last
  linear_combination -ht / 3

theorem Separated.three_center (h : Separated p) (hn : p.n = 1) :
    (p.S (p.b+1) - p.R (p.b+1)).coeff 1 = -p.J.coeff p.b * p.lam := by
  have he := congrArg (fun P : K[X] => P.coeff 0) (h.three_next hn)
  change (p.R _).coeff 0 = (p.S _).coeff 0 at he
  rw [Data.R_three_const hn,Data.S_three_const hn] at he
  have hg : p.G.coeff (p.b+1) = p.J.coeff p.b * p.lam + shift p.J 1 p.b := by
    rw [Data.G_three hn,h.three_delta hn,mul_zero,zero_add,shift_succ,shift_zero,shift_succ]
  rw [coeff_sub,Data.S_three_linear hn,Data.R_three_linear hn]
  simp only [shift_succ,shift_zero,hg] at he ⊢
  linear_combination -2 * he

theorem Separated.three_not_second (h : Separated p) (hn : p.n = 1)
    (hc : p.cut (p.b+1) = 2) : False := by
  have he : p.b+p.n+2 ≤ p.b+1+2 := by omega
  have hd := (natDegree_sub_le _ _).trans (max_le (h.degree_S_at he) (h.degree_R_at he))
  have hp := h.high (p.b+1)
  rw [hc] at hp
  obtain ⟨h₁,h₀⟩ := quadratic_divisible hd hp
  rw [h.three_square hn,coeff_sub,h.R_const_zero le_rfl,Data.S_three_const hn] at h₀
  have hb : 0 < p.b := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,shift_succ,shift_base,sub_zero] at h₀
    exact h.first h₀.symm
  rw [h.three_square hn,h.three_center hn] at h₁
  rcases h.three_lambda hn hb with hl|hl
  · rw [hl,mul_zero] at h₁
    apply h.last
    linear_combination h₁ / 2
  rw [hl,mul_one] at h₁
  apply h.last
  linear_combination h₁

theorem Separated.three_linear_zero (h : Separated p) (hn : p.n = 1)
    (hc : p.cut (p.b+1) = 1) (hj : j ≤ p.b+1) : (p.R j).coeff 1 = 0 :=
  h.low_coeff h.epsilon (by have := h.mono hj; omega)

theorem Separated.three_first_pos (h : Separated p) (hn : p.n = 1)
    (hc : p.cut (p.b+1) = 1) : 0 < p.b := by
  by_contra! hh
  have hv := h.eval_one h.cut_middle.1
  rw [Data.R_three_eval hn,Data.S_three_eval hn,h.three_top hn,h.R_const_zero le_rfl,
    h.three_linear_zero hn hc le_rfl,
    coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (Nat.lt_succ_self _))] at hv
  rw [Nat.eq_zero_of_le_zero hh] at hv
  simp only [shift_succ,shift_zero,shift_base,mul_zero,zero_add,add_zero] at hv
  apply h.first
  linear_combination -hv

theorem Separated.three_third_const (h : Separated p) (hn : p.n = 1)
    (hc : p.cut (p.b+1) = 1) :
    (p.R 3).coeff 0 = 0 ∨ (p.R 3).coeff 0 = p.J.coeff 0 := by
  rcases lt_or_ge (p.cut 3) 3 with hl|hl
  · exact .inl (h.low_coeff h.epsilon (by omega))
  right
  have hb : p.b ≤ 1 := by
    by_contra! ht
    have := h.mono (show 3 ≤ p.b+1 by omega)
    omega
  have he : p.b+p.n+2 ≤ 3+2 := by omega
  rw [h.cut_full (h.degree_S_at he) (h.degree_R_at he) hl,Data.S_three_const hn]
  simp

theorem Separated.three_not_first (h : Separated p) (hn : p.n = 1)
    (hc : p.cut (p.b+1) = 1) : False := by
  have hb := h.three_first_pos hn hc
  have h₁ := h.three_linear_zero hn hc (show 1 ≤ p.b+1 by omega)
  rw [Data.R_three_linear hn,shift_succ,shift_zero,h.three_D0 hn hb,Data.G_three hn,
    h.three_delta hn,mul_zero,zero_add,shift_succ,shift_zero,shift_succ,shift_base,add_zero] at h₁
  have hl : p.lam = 0 := by
    apply (mul_eq_zero.mp (show p.J.coeff 0 * p.lam = 0 from ?_)).resolve_left h.first
    linear_combination h₁
  have h₂ := h.three_linear_zero hn hc (show 2 ≤ p.b+1 by omega)
  have hh := h.three_third_const hn hc
  rw [Data.R_three_linear hn] at h₂
  rw [Data.R_three_const hn] at hh
  simp only [Data.G_three hn,h.three_delta hn,hl,shift_succ,shift_zero,mul_zero,zero_add] at h₂ hh
  rcases hh with ht|ht
  · apply h.first
    linear_combination h₂ - 2 * ht
  apply h.first
  linear_combination (h₂ - 2 * ht) / 3

theorem Separated.not_three (h : Separated p) (hn : p.n = 1) : False := by
  have hc := h.cut_middle
  rcases show p.cut (p.b+1) = 1 ∨ p.cut (p.b+1) = 2 by omega with he|he
  · exact h.three_not_first hn he
  exact h.three_not_second hn he

/-- The coefficient-level obstruction, valid in any characteristic zero field. -/
theorem Separated.impossible (h : Separated p) : False := by
  have hn := h.small
  rcases show p.n = 0 ∨ p.n = 1 by omega with he|he
  · exact h.not_two he
  exact h.not_three he

end StanleyM3.Obstruction
