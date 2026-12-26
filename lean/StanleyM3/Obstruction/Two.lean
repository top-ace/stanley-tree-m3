module
public import StanleyM3.Obstruction.Boundary

/-! The case N=2. Clearing powers of two keeps the first coordinate
of the coefficient recurrence odd, contradicting its terminal condition. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] {p : Data K} {j b : ℕ}

theorem Data.S_two (hn : p.n = 0) (j : ℕ) :
    (p.S j).eval 1 = p.J.coeff j + 2 * shift p.J 1 j + shift p.J 2 j := by
  rw [Data.S,upper,hn,eval_eq_sum_range' (n := 3) ((column_bound _ _ _).trans_lt (by decide))]
  simp [Finset.sum_range_succ,column_coeff,Nat.choose,shift]
  ring

theorem Data.R_two_const (hn : p.n = 0) (j : ℕ) :
    (p.R j).coeff 0 = shift p.D 1 j -
      (p.J.coeff j * p.δ + shift p.J 1 j * p.lam + shift p.J 2 j * (1/2)) := by
  rw [Data.R,lower,hn,coeff_sub,column_coeff,column_last,quad_product]
  simp [shift]

theorem Data.R_two_linear (hn : p.n = 0) (j : ℕ) : (p.R j).coeff 1 = p.D.coeff j := by
  rw [Data.R,lower,hn,coeff_sub,column_last,column_over _ _ (by decide),sub_zero]

variable [CharZero K]

theorem Separated.R_const_zero (h : Separated p) (hj : j ≤ p.b+1) :
    (p.R j).coeff 0 = 0 :=
  h.low_coeff h.epsilon (by have := (h.mono hj).trans h.cut_middle.2; omega)

theorem Separated.D_two_eval (h : Separated p) (hn : p.n = 0) (hj : j ≤ p.b+1)
    (he : 0 < p.cut j) :
    p.D.coeff j = p.J.coeff j + 2 * shift p.J 1 j + shift p.J 2 j := by
  have hd : (p.R j).natDegree < 2 := by have := p.degree_R j; omega
  have hv := h.eval_one he
  rw [eval_eq_sum_range' hd,Data.S_two hn] at hv
  simpa only [sum_range_succ,sum_range_zero,zero_add,one_pow,mul_one,h.R_const_zero hj,
    Data.R_two_linear hn] using hv

omit [CharZero K] in
theorem Separated.D_two_zero (h : Separated p) (hn : p.n = 0) (he : p.cut j = 0) :
    p.D.coeff j = 0 := by
  rw [← Data.R_two_linear hn,h.cut_zero he,coeff_zero]

theorem Separated.two_terminal (h : Separated p) (hn : p.n = 0) :
    2 * shift p.J 1 p.b + p.J.coeff p.b = 0 := by
  have he := h.D_two_eval hn le_rfl h.cut_middle.1
  have ht := h.top_eq
  rw [hn,Nat.cast_zero] at ht
  rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (Nat.lt_succ_self _)),
    shift_succ,shift_zero,shift_succ] at he
  linear_combination 2 * (ht - he)

theorem Separated.two_pos (h : Separated p) (hn : p.n = 0) : 0 < p.b := by
  by_contra! hh
  have he := h.two_terminal hn
  rw [Nat.eq_zero_of_le_zero hh,shift_base,mul_zero,zero_add] at he
  exact h.first he

theorem Separated.two_delta (h : Separated p) (hn : p.n = 0) : p.δ = 0 := by
  have he := h.R_const_zero (Nat.zero_le _)
  rw [Data.R_two_const hn] at he
  apply (mul_eq_zero.mp (show p.J.coeff 0 * p.δ = 0 from ?_)).resolve_left h.first
  simpa using he

theorem Separated.D_two (h : Separated p) (hn : p.n = 0) (hj : j ≤ p.b) :
    p.D.coeff j = p.J.coeff j * p.lam + shift p.J 1 j * (1/2) := by
  have he := h.R_const_zero (Nat.succ_le_succ hj)
  rw [Data.R_two_const hn,shift_succ,shift_zero,h.two_delta hn,shift_succ,shift_zero,
    shift_succ,mul_zero,zero_add,sub_eq_zero] at he
  exact he

theorem Separated.two_lambda (h : Separated p) (hn : p.n = 0) : p.lam = 0 := by
  have he := h.D_two hn (Nat.zero_le _)
  rw [shift_base,zero_mul,add_zero] at he
  rcases (p.cut 0).eq_zero_or_pos with hz|hz
  · rw [h.D_two_zero hn hz] at he
    exact (mul_eq_zero.mp he.symm).resolve_left h.first
  have hi := h.D_two_eval hn (Nat.zero_le _) hz
  rw [shift_base,shift_base,mul_zero,add_zero,add_zero] at hi
  have hl : p.lam = 1 := mul_left_cancel₀ h.first (he.symm.trans (by rw [hi,mul_one]))
  have hj := h.D_two hn (h.two_pos hn)
  have hk := h.D_two_eval hn (show 1 ≤ p.b+1 by omega) (hz.trans_le (h.mono (Nat.zero_le _)))
  simp only [hl,shift_succ,shift_zero,shift_base,mul_one,add_zero] at hj hk
  exfalso
  apply h.first
  linear_combination 2 * (hj - hk) / 3

theorem Separated.two_first_cut (h : Separated p) (hn : p.n = 0) : 0 < p.cut 1 := by
  by_contra! he
  have hj := h.D_two hn (h.two_pos hn)
  rw [h.D_two_zero hn (Nat.eq_zero_of_le_zero he),h.two_lambda hn,shift_succ,shift_zero] at hj
  apply h.first
  linear_combination -2 * hj

theorem Separated.two_recurrence (h : Separated p) (hn : p.n = 0) (hj : j < p.b) :
    2 * p.J.coeff (j+1) + 3 * p.J.coeff j + 2 * shift p.J 1 j = 0 := by
  have he := h.D_two hn hj
  have ht := h.D_two_eval hn (show j+1 ≤ p.b+1 by omega)
    ((h.two_first_cut hn).trans_le (h.mono (by omega)))
  rw [h.two_lambda hn,shift_succ,shift_zero] at he
  rw [shift_succ,shift_zero,shift_succ] at ht
  linear_combination 2 * (he - ht)

theorem odd_recurrence (J : K[X]) (h₀ : J.coeff 0 ≠ 0)
    (hr : ∀ j < b, 2 * J.coeff (j+1) + 3 * J.coeff j + 2 * shift J 1 j = 0)
    (ht : 2 * shift J 1 b + J.coeff b = 0) : False := by
  have h (j : ℕ) (hj : j ≤ b) : ∃ a d : ℤ, a % 2 = 1 ∧
      (-2 : K)^j * J.coeff j = a * J.coeff 0 ∧
      (-2 : K)^j * shift J 1 j = d * J.coeff 0 := by
    induction j with
    | zero => exact ⟨1,0,by decide,by simp,by simp⟩
    | succ j ih =>
      obtain ⟨a,d,ha,hj₁,hj₂⟩ := ih (by omega)
      refine ⟨3*a+2*d,-2*a,by omega,?_,?_⟩
      · push_cast
        rw [pow_succ]
        linear_combination 3 * hj₁ + 2 * hj₂ - (-2:K)^j * (hr j hj)
      push_cast
      rw [pow_succ,shift_succ,shift_zero]
      linear_combination -2 * hj₁
  obtain ⟨a,d,ha,h₁,h₂⟩ := h b le_rfl
  have he : ((a+2*d : ℤ) : K) * J.coeff 0 = 0 := by
    push_cast
    linear_combination (-2:K)^b * ht - h₁ - 2 * h₂
  have hz : a+2*d = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h₀)
  omega

theorem Separated.not_two (h : Separated p) (hn : p.n = 0) : False :=
  odd_recurrence p.J h.first (fun _ hj => h.two_recurrence hn hj) (h.two_terminal hn)

end StanleyM3.Obstruction
