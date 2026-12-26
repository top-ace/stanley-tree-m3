module
public import StanleyM3.Cross.Nodes

/-! A proper polar part with no simple pole has a rational primitive.
The degree bound at infinity will rule this out for a nonzero constant
numerator supported on two or more distinct centres. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {K : Type} [Field K] [CharZero K] {P Q : K[X]} {a b : K} {n r : ℕ}

theorem euler_inverse (hd : P.natDegree < n) :
    ∃ Q : K[X], Q.natDegree < n ∧ X * derivative Q - C (n:K)*Q = P := by
  let Q : K[X] := ∑ i ∈ range n, C (P.coeff i / ((i:K)-n)) * X^i
  have hc (i : ℕ) : Q.coeff i = P.coeff i / ((i:K)-n) := by
    unfold Q
    rw [finsetSum_coeff]
    by_cases hi : i < n
    · rw [sum_eq_single_of_mem i (mem_range.mpr hi),coeff_C_mul_X_pow,ite_eq_left rfl]
      exact fun j _ hj => by rw [coeff_C_mul_X_pow,ite_eq_right hj.symm]
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_le (le_of_not_gt hi)),zero_div]
    exact sum_eq_zero fun j hj => by
      rw [coeff_C_mul_X_pow,ite_eq_right ((mem_range.mp hj).trans_le (le_of_not_gt hi)).ne']
  have he (i : ℕ) : Q.coeff i * ((i:K)-n) = P.coeff i := by
    rw [hc]
    by_cases hi : i=n
    · subst i
      rw [coeff_eq_zero_of_natDegree_lt hd,zero_div,zero_mul]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Nat.cast_injective.ne hi))
  have hw (i : ℕ) : (X*derivative Q).coeff i = Q.coeff i*i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]
  refine ⟨Q,?_,?_⟩
  · apply lt_of_not_ge
    intro hn
    have h₀ : Q ≠ 0 := by intro h;rw [h,natDegree_zero] at hn;omega
    apply leadingCoeff_ne_zero.mpr h₀
    rw [leadingCoeff,hc,coeff_eq_zero_of_natDegree_lt (hd.trans_le hn),zero_div]
  ext i
  rw [coeff_sub,hw,coeff_C_mul]
  linear_combination he i

theorem polar_primitive (hd : P.natDegree < n) (a : K) :
    ∃ Q : K[X], Q.natDegree < n ∧ (X-C a) * derivative Q - C (n:K)*Q = P := by
  obtain ⟨Q,hq,he⟩ := euler_inverse (P:=P.comp (X+C a)) (n:=n)
    (by rw [natDegree_comp,natDegree_X_add_C,mul_one];exact hd)
  refine ⟨Q.comp (X-C a),by rw [natDegree_comp,natDegree_X_sub_C,mul_one];exact hq,?_⟩
  have h := congrArg (fun f : K[X] => f.comp (X-C a)) he
  simp only [sub_comp,mul_comp,X_comp,C_comp,comp_assoc,add_comp,sub_add_cancel,comp_X] at h
  rw [derivative_comp,map_sub,derivative_X,derivative_C,sub_zero,one_mul]
  exact h

def wr (P Q : K[X]) := derivative P*Q-P*derivative Q

omit [CharZero K] in
theorem wr_eq (P Q U : K[X]) : wr (P*U) (Q*U) = wr P Q * U^2 := by
  rw [wr,wr,derivative_mul,derivative_mul]
  ring

omit [CharZero K] in
theorem wr_polar {n : ℕ} (hn : 0 < n) (he : (X-C a) * derivative Q - C (n:K)*Q = P) :
    wr Q ((X-C a)^n) = P * (X-C a)^(n-1) := by
  rw [wr,derivative_pow,map_sub,derivative_X,derivative_C,sub_zero,mul_one,← he,
    show ((X-C a)^n) = (X-C a)*(X-C a)^(n-1) by rw [← pow_succ',Nat.sub_add_cancel hn],
    C_eq_natCast]
  ring

theorem wr_high (hp : P ≠ 0) (hd : P.natDegree < Q.natDegree) :
    Q.natDegree ≤ (wr P Q).natDegree+1 := by
  have hq : Q ≠ 0 := by intro h;rw [h,natDegree_zero] at hd;omega
  let i := P.natDegree+Q.natDegree-1
  have h₁ : (P*derivative Q).coeff i = P.leadingCoeff * (Q.leadingCoeff * Q.natDegree) := by
    rw [show i=P.natDegree+(derivative Q).natDegree by
      dsimp [i]; rw [natDegree_derivative];omega,
      coeff_mul_degree_add_degree,leadingCoeff_derivative]
  have h₂ : (derivative P*Q).coeff i = (P.leadingCoeff * P.natDegree) * Q.leadingCoeff := by
    by_cases e : P.natDegree = 0
    · rw [derivative_eq_zero.mpr e,e,zero_mul,coeff_zero,Nat.cast_zero,mul_zero,zero_mul]
    rw [show i=(derivative P).natDegree+Q.natDegree by
      dsimp [i]; rw [natDegree_derivative];omega,
      coeff_mul_degree_add_degree,leadingCoeff_derivative]
  have h : (wr P Q).coeff i ≠ 0 := by
    rw [wr,coeff_sub,h₁,h₂]
    convert mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq))
      (sub_ne_zero.mpr (Nat.cast_injective (R:=K) |>.ne hd.ne)) using 1
    ring
  have hh := le_natDegree_of_ne_zero h
  dsimp [i] at hh
  omega

end StanleyM3.Cross
