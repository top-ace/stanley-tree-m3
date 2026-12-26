module
public import StanleyM3.Obstruction.Separation

/-! The three boundary coefficients needed for the large-N exclusion.
We compare undivided coefficients so that the only nonvanishing condition
needed here is J_b ≠ 0. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial
variable {K : Type*} [Field K] {p : Data K}

theorem Data.S_end (p : Data K) :
    (p.S (p.b+p.n+2)).coeff 0 = p.J.coeff p.b := by
  rw [Data.S,upper,column_coeff,Nat.sub_zero,add_assoc,coeff_mul_X_pow,
    Nat.choose_zero_right,Nat.cast_one,mul_one]

theorem Data.S_next (p : Data K) :
    (p.S (p.b+p.n+1)).coeff 1 = p.J.coeff p.b * ((p.n:K)+2) := by
  rw [Data.S,upper,column_coeff,show p.n + 2 - 1 = p.n + 1 by omega,add_assoc,
    coeff_mul_X_pow,Nat.choose_one_right,Nat.cast_add,Nat.cast_ofNat]

theorem Data.S_middle (p : Data K) :
    (p.S (p.b+1)).coeff (p.n+1) = p.J.coeff p.b * ((p.n:K)+2) := by
  rw [Data.S,upper,column_coeff,show p.n+2-(p.n+1) = 1 by omega,coeff_mul_X_pow,
    Nat.choose_succ_self_right]
  push_cast
  ring

theorem Data.R_middle (p : Data K) :
    (p.R (p.b+1)).coeff (p.n+1) = p.D.coeff (p.b+1) := by
  rw [Data.R,lower,coeff_sub,column_last,column_over _ _ (Nat.lt_succ_self p.n),sub_zero]

theorem Separated.R_end (h : Separated p) :
    (p.R (p.b+p.n+2)).coeff 0 = p.D.coeff (p.b+1) - p.J.coeff p.b * (((p.n:K)+1)/2) := by
  rw [Data.R,lower,coeff_sub,column_coeff,column_coeff,Nat.sub_zero,Nat.sub_zero,
    show p.b+p.n+2=p.b+1+(p.n+1) by omega,coeff_mul_X_pow,
    show p.b+1+(p.n+1)=p.b+2+p.n by omega,coeff_mul_X_pow,quad_product_last h.degree]
  simp

theorem Separated.R_next (h : Separated p) (hn : 0 < p.n) :
    (p.R (p.b+p.n+1)).coeff 1 =
      p.D.coeff (p.b+1) * ((p.n:K)+1) - p.J.coeff p.b * (((p.n:K)+1)/2) * p.n := by
  rw [Data.R,lower,coeff_sub,column_coeff,column_coeff,Nat.add_sub_cancel,
    show p.b+p.n+1=p.b+1+p.n by omega,coeff_mul_X_pow,
    show p.b+1+p.n=p.b+2+(p.n-1) by omega,coeff_mul_X_pow,quad_product_last h.degree]
  simp

variable [CharZero K]

theorem Separated.top_options (h : Separated p) :
    p.D.coeff (p.b+1) = p.J.coeff p.b * (((p.n:K)+1)/2) ∨
    p.D.coeff (p.b+1) = p.J.coeff p.b * (((p.n:K)+3)/2) := by
  have hj : p.b+p.n+2 ≤ p.b+p.n+2+0 := le_rfl
  have hb := h.binary (h.degree_S_at hj) (h.degree_R_at hj) (.inr (by omega))
  rw [p.S_end,h.R_end] at hb
  rcases hb with h₀|h₀
  · exact .inl (sub_eq_zero.mp h₀)
  right
  linear_combination h₀

theorem Separated.middle_ne_zero (h : Separated p) :
    (p.R (p.b+1)).coeff (p.n+1) ≠ 0 := by
  rw [p.R_middle]
  have hi (k : ℕ) (hk : 0 < k) : p.J.coeff p.b * (((p.n:K)+k)/2) ≠ 0 := by
    apply mul_ne_zero h.last
    apply div_ne_zero _ (by norm_num)
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  rcases h.top_options with he|he
  · rw [he]; simpa using hi 1 (by decide)
  rw [he]; simpa using hi 3 (by decide)

theorem Separated.middle_diff (h : Separated p) :
    (p.R (p.b+1)).coeff (p.n+1) ≠ (p.S (p.b+1)).coeff (p.n+1) := by
  rw [p.R_middle,p.S_middle]
  have hi (k : ℕ) (hk : 0 < k) : p.J.coeff p.b * ((p.n:K)+k) ≠ 0 := by
    rw [← Nat.cast_add]
    exact mul_ne_zero h.last (Nat.cast_ne_zero.mpr (by omega))
  intro he
  rcases h.top_options with hh|hh
  · apply hi 3 (by decide)
    rw [Nat.cast_ofNat]
    linear_combination 2 * (hh - he)
  apply hi 1 (by decide)
  rw [Nat.cast_one]
  linear_combination 2 * (hh - he)

theorem Separated.cut_middle (h : Separated p) :
    0 < p.cut (p.b+1) ∧ p.cut (p.b+1) ≤ p.n+1 := by
  constructor
  · by_contra! hh
    exact h.middle_ne_zero (by rw [h.cut_zero (Nat.eq_zero_of_le_zero hh),coeff_zero])
  by_contra! hh
  have he : p.b+p.n+2 ≤ p.b+1+(p.n+1) := by omega
  exact h.middle_diff (by rw [h.cut_full (h.degree_S_at he) (h.degree_R_at he) hh])

theorem Separated.epsilon (h : Separated p) : p.ε = true := by
  cases he : p.ε with
  | false =>
    exact (h.middle_ne_zero ((degree_lt_iff_coeff_zero _ _).mp (h.low₀ he _)
      _ h.cut_middle.2)).elim
  | true => rfl

theorem Separated.top_eq (h : Separated p) :
    p.D.coeff (p.b+1) = p.J.coeff p.b * (((p.n:K)+3)/2) := by
  have he : p.b+p.n+2 ≤ p.b+p.n+2+0 := le_rfl
  have hh := h.cut_middle.1.trans_le (h.mono (show p.b+1 ≤ p.b+p.n+2 by omega))
  have hc := congrArg (fun Q : K[X] => Q.coeff 0)
    (h.cut_full (h.degree_S_at he) (h.degree_R_at he) hh)
  change (p.R _).coeff 0 = (p.S _).coeff 0 at hc
  rw [h.R_end,p.S_end] at hc
  linear_combination hc

theorem Separated.small (h : Separated p) : p.n ≤ 1 := by
  by_contra! hn
  have he : p.b+p.n+2 ≤ p.b+p.n+1+1 := le_rfl
  have hc := h.binary (h.degree_S_at he) (h.degree_R_at he) (.inr (by omega))
  rw [p.S_next,h.R_next (by omega),h.top_eq] at hc
  rcases hc with hh|hh
  · have hz : p.J.coeff p.b * ((p.n:K)+1) = 0 := by linear_combination 2 * hh / 3
    apply (mul_ne_zero h.last _ hz)
    exact_mod_cast (show p.n+1 ≠ 0 by omega)
  have hz : p.J.coeff p.b * ((p.n:K)-1) = 0 := by linear_combination 2 * hh
  apply (mul_ne_zero h.last _ hz)
  exact sub_ne_zero.mpr (by exact_mod_cast (show p.n ≠ 1 by omega))

end StanleyM3.Obstruction
