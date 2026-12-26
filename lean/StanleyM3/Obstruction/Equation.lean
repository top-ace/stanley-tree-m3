module
public import StanleyM3.Obstruction.ReverseSum

/-! The first cost equation with two free marks, and its restriction to
one nonfree monomial of given original weight. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {w : Window} {ν : Exp} {D T F : R} {d i : ℕ}

/-- The exact two-free-mark relation and original weight bounds. -/
structure Equation (w : Window) (F T D : R) : Prop where
  eq : F = T * factor w w.η + D * (p w.a + factor w w.ε)^(w.n+3)
  low : M3.Agree (w.a*(w.n+2)+w.s+1) F 0
  high : (wt F).natDegree ≤ w.a*(w.n+3)+w.s₀
  minor : (wt D).natDegree ≤ w.s

def raw (w : Window) (ν : Exp) (T : R) : ℚ[X][Y] :=
  ∑ j ∈ range (w.n+3), rowPoly w ν T j

theorem raw_eval (w : Window) (ν : Exp) (T : R) :
    (raw w ν T).eval (x₀ w.ε) = collected w (pick w ν T) := by
  simp only [raw,eval_finsetSum,row_eval,collected]

theorem raw_deriv (w : Window) (ν : Exp) (T : R) :
    (derivative (raw w ν T)).eval (x₀ w.ε) = collectedDx w (pick w ν T) := by
  simp only [raw,map_sum,eval_finsetSum,row_deriv,collectedDx]

theorem Equation.lower_of_pick (h : Equation w F T D) (hi : i ≤ d)
    (hne : pick w ν F d i ≠ 0) :
    w.a*(w.n+2)+w.s+w.k*i < orig ν+w.a*d := by
  rw [← marked_weight w ν hi]
  exact Nat.add_lt_add_right (coeff_weight_ge h.low hne) _

theorem Equation.upper_of_pick (h : Equation w F T D) (hi : i ≤ d)
    (hne : pick w ν F d i ≠ 0) :
    orig ν+w.a*d ≤ w.a*(w.n+3)+w.s₀+w.k*i := by
  rw [← marked_weight w ν hi]
  exact Nat.add_le_add_right (coeff_weight_le h.high hne) _

theorem Equation.low_row (h : Equation w F T D) (hw : orig ν ≤ w.s) (hd : d ≤ w.n+2) :
    rowPoly w ν F d = 0 := by
  apply row_zero
  intro i hi
  by_contra hn
  have := h.lower_of_pick hi hn
  have := Nat.mul_le_mul_left w.a hd
  omega

theorem marker_add_one (w : Window) :
    1 + marker w.η = C (w.weightBit : ℚ[X]) := by
  cases he : w.η <;> simp [Window.weightBit,marker,he]

theorem marker_eval (w : Window) :
    (Y + marker w.ε).eval (x₀ w.ε) = -1 := by
  cases w.ε <;> simp [x₀,marker]
  ring

theorem Equation.reverse (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : orig ν ≤ w.s) :
    C (w.weightBit : ℚ[X]) * raw w ν T = C (C (D.coeff ν)) *
      (((Y+marker w.ε)+1-C w.weightBit)^(w.n+3) - ((Y+marker w.ε)+1)^(w.n+3)) := by
  have hz (d : ℕ) (hd : d < w.n+3) :
      rowPoly w ν (T*factor w w.η) d +
        C (C (D.coeff ν)) * (Y+marker w.ε)^d * ((w.n+3).choose d : ℚ[X][Y]) = 0 := by
    rw [← minor_power hν h.minor hk,← row_add,← h.eq]
    exact h.low_row hs (by omega)
  rw [← marker_add_one,show (Y+marker w.ε)+1-(1+marker w.η)=Y+marker w.ε-marker w.η by ring]
  exact reverse_identity (row_factor_zero hν _ _) (fun d => row_factor hν _ d _) hz

theorem Equation.low_value (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : orig ν ≤ w.s) :
    collected w (pick w ν T) =
      C ((D.coeff ν) * (-1)^(w.n+3)) * w.weightBit^(w.n+2) := by
  have he := congrArg (eval (x₀ w.ε)) (h.reverse hν hk hs)
  rw [eval_mul,eval_C,raw_eval,eval_mul,eval_C,eval_sub,eval_pow,eval_sub,eval_add,
    marker_eval,eval_one,neg_add_cancel,zero_sub,eval_C,eval_pow,eval_add,marker_eval,
    eval_one,neg_add_cancel,zero_pow (by omega),sub_zero] at he
  have hn : (w.weightBit : ℚ[X]) ≠ 0 := by unfold Window.weightBit; split <;> simp
  apply mul_left_cancel₀ hn
  rw [neg_pow] at he
  rw [he,map_mul,map_pow,map_neg,map_one,pow_succ _ (w.n+2)]
  ring

theorem Equation.low_derivative (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : orig ν ≤ w.s) :
    collectedDx w (pick w ν T) =
      -((w.n+3:ℕ) : ℚ[X]) * C ((D.coeff ν) * (-1)^(w.n+3)) * w.weightBit^(w.n+1) := by
  have he := congrArg (fun Q : ℚ[X][Y] => (derivative Q).eval (x₀ w.ε)) (h.reverse hν hk hs)
  have hm : derivative (marker w.ε) = 0 := by unfold marker; split <;> simp
  have hv := marker_eval w
  rw [eval_add] at hv
  simp only [derivative_C_mul,derivative_sub,derivative_pow_succ,derivative_add,
    derivative_X,hm,derivative_C,derivative_one,add_zero,sub_zero,mul_one,
    eval_mul,eval_C,raw_deriv,eval_sub,eval_pow,eval_add,hv,eval_one,
    neg_add_cancel,zero_sub,zero_pow (show w.n+2 ≠ 0 by omega)] at he
  have hn : (w.weightBit : ℚ[X]) ≠ 0 := by unfold Window.weightBit; split <;> simp
  apply mul_left_cancel₀ hn
  rw [neg_pow] at he
  rw [he,map_mul,map_pow,map_neg,map_one]
  push_cast
  ring

end StanleyM3.Obstruction
