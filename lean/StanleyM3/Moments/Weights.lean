module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Ring

/-! Interpolation in the exponents of the shifted-power rows. The row at
zero is the derivative with respect to the exponent, hence the log row. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Finset Polynomial

/-- Coefficient of the (j+1)st power after dividing a shifted row by b. -/
def weight (b j : ℕ) : ℚ :=
  (descPochhammer ℚ j).eval ((b : ℚ) - 1) / (j+1).factorial

theorem mul_weight (b j : ℕ) : (b : ℚ) * weight b j = b.choose (j+1) := by
  have hd := descPochhammer_eval_eq_descFactorial ℚ b (j+1)
  rw [descPochhammer_succ_left,eval_mul,eval_X,eval_comp,eval_sub,eval_X,eval_one,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at hd
  rw [weight,← mul_div_assoc,hd,mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem weight_log (j : ℕ) : weight 0 j = (-1 : ℚ)^j / (j+1) := by
  have hd (k : ℕ) : (descPochhammer ℚ k).eval (-1) =
      (-1 : ℚ)^k * k.factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_eval,ih,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      ring
  rw [weight,Nat.cast_zero,zero_sub,hd,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    mul_div_mul_right]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem weight_vanish {j b : ℕ} (h : b < j) : weight (b+1) j = 0 := by
  rw [weight,Nat.cast_succ,add_sub_cancel_right,descPochhammer_eval_natCast_of_lt h,zero_div]

theorem weight_diagonal (j : ℕ) : weight (j+1) j ≠ 0 := by
  intro he
  have h := mul_weight (j+1) j
  simp [he] at h

theorem weight_interpolation {r : ℕ} {b : Fin r → ℕ} (hb : Function.Injective b)
    {v : ℕ → ℚ} (h : ∀ i, ∑ j ∈ range r, weight (b i) j * v j = 0) :
    ∀ j < r, v j = 0 := by
  let P := ∑ j ∈ range r, descPochhammer ℚ j * C (v j / (j+1).factorial)
  have he (a : ℕ) : P.eval ((a : ℚ)-1) = ∑ j ∈ range r, weight a j * v j := by
    simp only [P,eval_finsetSum,eval_mul,eval_C]
    exact sum_congr rfl fun j _ => by rw [weight,div_mul_eq_mul_div,mul_div_assoc]
  have hi : Function.Injective (fun i => (b i : ℚ) - 1) :=
    fun _ _ he => hb (Nat.cast_injective (sub_left_inj.mp he))
  intro j hj
  have hP : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hi
      (fun i => (he (b i)).trans (h i))
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := r-1) ?_) (by omega)
    intro k hk
    refine (natDegree_mul_C_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    exact Nat.le_sub_one_of_lt (mem_range.mp hk)
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hh := he (j+1)
    rw [hP,eval_zero,sum_eq_single_of_mem j (mem_range.mpr hj)] at hh
    · exact (mul_eq_zero.mp hh.symm).resolve_left (weight_diagonal j)
    intro k _ hne
    rcases lt_or_gt_of_ne hne with hk|hk
    · rw [ih k hk (hk.trans hj),mul_zero]
    rw [weight_vanish hk,zero_mul]

/-- Scalar interpolation separates vector-valued moments as well. In
particular the coefficient algebra need not be reduced. -/
theorem weight_injective {r : ℕ} {b : Fin r → ℕ} (hb : Function.Injective b)
    {A : Type*} [AddCommGroup A] [Module ℚ A] {v : ℕ → A}
    (h : ∀ i, ∑ j ∈ range r, weight (b i) j • v j = 0) :
    ∀ j < r, v j = 0 := by
  intro j hj
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun φ => ?_
  refine weight_interpolation hb (v := fun k => φ (v k)) ?_ j hj
  intro i
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg φ (h i)

end StanleyM3.Moments
