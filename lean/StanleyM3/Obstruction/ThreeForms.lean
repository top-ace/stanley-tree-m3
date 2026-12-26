module
public import StanleyM3.Obstruction.Two

/-! Exact coefficient extraction for N = 3. All coefficients here are
taken in y, with the negative-index convention absorbed in `shift`. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] {p : Data K} {j : ℕ}

def Data.G (p : Data K) : K[X] := p.J * quad p.n p.δ p.lam

theorem Data.S_three_const (hn : p.n = 1) (j : ℕ) :
    (p.S j).coeff 0 = shift p.J 3 j := by
  rw [Data.S,upper,hn,column_coeff,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
  rfl

theorem Data.S_three_linear (hn : p.n = 1) (j : ℕ) :
    (p.S j).coeff 1 = 3 * shift p.J 2 j := by
  simp [Data.S,upper,hn,column_coeff,shift,mul_comm]

theorem Data.S_three_eval (hn : p.n = 1) (j : ℕ) :
    (p.S j).eval 1 =
      p.J.coeff j + 3 * shift p.J 1 j + 3 * shift p.J 2 j + shift p.J 3 j := by
  rw [Data.S,upper,hn,eval_eq_sum_range' (n := 4) ((column_bound _ _ _).trans_lt (by decide))]
  simp [Finset.sum_range_succ,column_coeff,Nat.choose,shift]
  ring

theorem Data.R_three_const (hn : p.n = 1) (j : ℕ) :
    (p.R j).coeff 0 = shift p.D 2 j - shift p.G 1 j := by
  simp [Data.R,lower,hn,column_coeff,shift,Data.G]

theorem Data.R_three_linear (hn : p.n = 1) (j : ℕ) :
    (p.R j).coeff 1 = 2 * shift p.D 1 j - p.G.coeff j := by
  simp [Data.R,lower,hn,column_coeff,shift,Data.G,mul_comm]

theorem Data.R_three_square (hn : p.n = 1) (j : ℕ) :
    (p.R j).coeff 2 = p.D.coeff j := by
  rw [Data.R,lower,hn,coeff_sub,column_last,column_over _ _ (by decide),sub_zero]

theorem Data.R_three_eval (hn : p.n = 1) (j : ℕ) :
    (p.R j).eval 1 = (p.R j).coeff 0 + (p.R j).coeff 1 + p.D.coeff j := by
  have hd : (p.R j).natDegree < 3 := by have := p.degree_R j; omega
  rw [eval_eq_sum_range' hd]
  simp [sum_range_succ,Data.R_three_square hn]

theorem quadratic_divisible {P : K[X]} (hd : P.natDegree ≤ 2) (hp : (X-1)^2 ∣ P) :
    P.coeff 1 = -2 * P.coeff 2 ∧ P.coeff 0 = P.coeff 2 := by
  by_cases hn : P = 0
  · simp [hn]
  obtain ⟨Q,hQ⟩ := hp
  rw [hQ] at hn hd ⊢
  have hq := right_ne_zero_of_mul hn
  rw [natDegree_mul (left_ne_zero_of_mul hn) hq,natDegree_pow,
    ← C_1,natDegree_X_sub_C] at hd
  rw [eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega),sub_sq]
  simp only [coeff_mul_C,coeff_add,coeff_sub,coeff_X_pow,
    coeff_ofNat_mul,mul_one,one_pow,coeff_one,coeff_X]
  norm_num

variable [CharZero K]

theorem Data.G_three (hn : p.n = 1) (j : ℕ) :
    p.G.coeff j = p.J.coeff j * p.δ + shift p.J 1 j * p.lam + shift p.J 2 j := by
  rw [Data.G,quad_product,hn]
  norm_num

theorem Separated.three_top (h : Separated p) (hn : p.n = 1) :
    p.D.coeff (p.b+1) = 2 * p.J.coeff p.b := by
  rw [h.top_eq,hn]
  push_cast
  ring

theorem Separated.three_square (h : Separated p) (hn : p.n = 1) :
    (p.S (p.b+1) - p.R (p.b+1)).coeff 2 = p.J.coeff p.b := by
  have he := p.S_middle
  rw [hn] at he
  rw [coeff_sub,he,Data.R_three_square hn,h.three_top hn]
  push_cast
  ring

theorem Separated.three_delta (h : Separated p) (hn : p.n = 1) : p.δ = 0 := by
  have he := h.R_const_zero (show 1 ≤ p.b+1 by omega)
  rw [Data.R_three_const hn,shift_succ,shift_succ,shift_zero,Data.G_three hn] at he
  apply (mul_eq_zero.mp (show p.J.coeff 0 * p.δ = 0 from ?_)).resolve_left h.first
  simpa using he

theorem Separated.three_D0 (h : Separated p) (hn : p.n = 1) (hb : 0 < p.b) :
    p.D.coeff 0 = p.J.coeff 0 * p.lam := by
  have he := h.R_const_zero (show 2 ≤ p.b+1 by omega)
  rw [Data.R_three_const hn] at he
  simpa [Data.G_three hn,h.three_delta hn,sub_eq_zero] using he

theorem Separated.three_lambda (h : Separated p) (hn : p.n = 1) (hb : 0 < p.b) :
    p.lam = 0 ∨ p.lam = 1 := by
  have he := h.three_D0 hn hb
  rcases (p.cut 0).eq_zero_or_pos with hz|hz
  · left
    rw [← Data.R_three_square hn,h.cut_zero hz,coeff_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left h.first
  right
  have hv := h.eval_one hz
  rw [Data.R_three_eval hn,Data.S_three_eval hn,h.R_const_zero (Nat.zero_le _),
    Data.R_three_linear hn,Data.G_three hn,h.three_delta hn,he] at hv
  simp only [shift_base,zero_mul,mul_zero,sub_zero,zero_add,add_zero] at hv
  exact mul_left_cancel₀ h.first (hv.trans (mul_one _).symm)

end StanleyM3.Obstruction
