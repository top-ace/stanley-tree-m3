module
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! ## The two forms in the truncation obstruction

We work in K[v][y], after setting P = 1, v = βU and cancelling the
common lowest power of v. Write N = n + 2, so all exponents are natural.
The operator `slice` extracts a coefficient of v as a polynomial in y. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] {b i j k n : ℕ} {P : K[X]}

def slice (F : K[X][Y]) (j : ℕ) : K[X] := (Bivariate.swap F).coeff j

@[simp] theorem slice_coeff (F : K[X][Y]) (j i : ℕ) :
    (slice F j).coeff i = (F.coeff i).coeff j := by
  unfold slice
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hP,hQ]
  | monomial n a =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,coeff_monomial]
    split <;> simp_all

/-- A column of P(v)(y+v)^n. -/
def column (P : K[X]) (n j : ℕ) : K[X] := slice (C P * (Y + C X)^n) j

theorem column_coeff (P : K[X]) (n j i : ℕ) :
    (column P n j).coeff i = (P * X^(n-i)).coeff j * (n.choose i : K) := by
  rw [column,slice_coeff,coeff_C_mul,coeff_X_add_C_pow,← mul_assoc,coeff_mul_natCast]

theorem column_at (P : K[X]) (n j i : ℕ) :
    (column P n (j+(n-i)) ).coeff i = P.coeff j * (n.choose i : K) := by
  rw [column_coeff,coeff_mul_X_pow]

theorem column_last (P : K[X]) (n j : ℕ) : (column P n j).coeff n = P.coeff j := by
  rw [column_coeff,Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,mul_one]

theorem column_over (P : K[X]) (j : ℕ) (hi : n < i) :
    (column P n j).coeff i = 0 := by
  rw [column_coeff,Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,mul_zero]

theorem column_bound (P : K[X]) (n j : ℕ) : (column P n j).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hi => column_over P j hi

theorem column_above (h : P.natDegree ≤ b) (hij : b+n < j+i) :
    (column P n j).coeff i = 0 := by
  rcases lt_or_ge n i with hi|hi
  · exact column_over _ _ hi
  rw [column_coeff,coeff_mul_X_pow',ite_eq_left (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]

theorem column_diagonal (h : P.natDegree ≤ b) (hj : b+n ≤ j+k) :
    (column P n j).natDegree ≤ k :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hi => column_above h (by omega)

theorem column_zero (h : P.natDegree ≤ b) (hj : b+n < j) : column P n j = 0 := by
  ext i
  rw [column_above h (by omega),coeff_zero]

/-- The leading form S = J(v)(y+v)^N. -/
def upper (J : K[X]) (n j : ℕ) : K[X] := column J (n+2) j

/-- The quadratic in the second form, with its prescribed highest coefficient. -/
def quad (n : ℕ) (δ lam : K) : K[X] :=
  C δ + C lam * X + C (((n+1 : ℕ) : K)/2) * X^2

/-- The lower-degree part R = D(v)(y+v)^(N-1) − J(v)g(v)(y+v)^(N-2). -/
def lower (J D : K[X]) (n : ℕ) (δ lam : K) (j : ℕ) : K[X] :=
  column D (n+1) j - column (J * quad n δ lam) n j

theorem lower_slice (J D : K[X]) (n : ℕ) (δ lam : K) (j : ℕ) :
    lower J D n δ lam j = slice (C D * (Y+C X)^(n+1) -
      C J * C (quad n δ lam) * (Y+C X)^n) j := by
  simp only [lower,column,slice,map_mul,map_sub,coeff_sub]

theorem lower_bound (J D : K[X]) (n : ℕ) (δ lam : K) (j : ℕ) :
    (lower J D n δ lam j).natDegree ≤ n+1 :=
  (natDegree_sub_le _ _).trans (max_le (column_bound _ _ _) ((column_bound _ _ _).trans (by omega)))

theorem quad_bound (n : ℕ) (δ lam : K) : (quad n δ lam).natDegree ≤ 2 := by
  rw [quad,add_comm,add_comm (C δ),← add_assoc]
  exact natDegree_quadratic_le

theorem quad_product_bound (h : P.natDegree ≤ b) (n : ℕ) (δ lam : K) :
    (P * quad n δ lam).natDegree ≤ b+2 :=
  natDegree_mul_le.trans (Nat.add_le_add h (quad_bound n δ lam))

/-- A missing coefficient with negative index is read as zero. -/
def shift (P : K[X]) (k j : ℕ) : K := (P * X^k).coeff j

@[simp] theorem shift_zero (P : K[X]) (j : ℕ) : shift P 0 j = P.coeff j := by
  simp [shift]

@[simp] theorem shift_base (P : K[X]) (k : ℕ) : shift P (k+1) 0 = 0 := by
  simp [shift]

@[simp] theorem shift_succ (P : K[X]) (k j : ℕ) :
    shift P (k+1) (j+1) = shift P k j := by
  rw [shift,pow_succ,← mul_assoc,coeff_mul_X,shift]

theorem quad_product (P : K[X]) (n : ℕ) (δ lam : K) (j : ℕ) :
    (P * quad n δ lam).coeff j =
      P.coeff j * δ + shift P 1 j * lam + shift P 2 j * (((n+1 : ℕ) : K)/2) := by
  rw [quad,mul_add,mul_add,coeff_add,coeff_add,coeff_mul_C,shift,shift,pow_one,
    mul_comm (C lam),mul_comm (C _ : K[X]),← mul_assoc,← mul_assoc,coeff_mul_C,coeff_mul_C]

theorem shift_last (h : P.natDegree ≤ b) {j k : ℕ} (hj : b+k < j) :
    shift P k j = 0 := by
  rw [shift,coeff_mul_X_pow',ite_eq_left (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem quad_product_last (h : P.natDegree ≤ b) (n : ℕ) (δ lam : K) :
    (P * quad n δ lam).coeff (b+2) = P.coeff b * (((n+1 : ℕ) : K)/2) := by
  rw [quad_product,coeff_eq_zero_of_natDegree_lt (by omega),shift_last h (by omega),
    shift_succ,shift_succ,shift_zero,zero_mul,zero_mul,zero_add,zero_add]

end StanleyM3.Obstruction
