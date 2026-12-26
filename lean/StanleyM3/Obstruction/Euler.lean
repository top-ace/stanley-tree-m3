module
public import StanleyM3.Obstruction.Normalize

/-! Euler's identity before and after evaluating x = −1−εz, y = 1+z.
The terms are genuine homogeneous polynomials in x,z, recorded by the
exponent of z. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Finset Polynomial
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] {ε : Bool} {d n j i : ℕ}

/-- x₀ as a polynomial in y. -/
def x₀ (ε : Bool) : K[X] := if ε then -X else -1

def term (ε : Bool) (d i : ℕ) (a : K) : K[X] :=
  C a * x₀ ε ^ (d-i) * (X-1)^i

def termDx (ε : Bool) (d i : ℕ) (a : K) : K[X] :=
  C a * ((d-i : ℕ) : K[X]) * x₀ ε ^ (d-i-1) * (X-1)^i

def piece (ε : Bool) (d : ℕ) (a : ℕ → K) : K[X] :=
  ∑ i ∈ range (d+1), term ε d i (a i)

def pieceDx (ε : Bool) (d : ℕ) (a : ℕ → K) : K[X] :=
  ∑ i ∈ range (d+1), termDx ε d i (a i)

theorem axis_derivative (ε : Bool) :
    (X-1) * derivative (x₀ ε : K[X]) - 1 = x₀ ε := by
  cases ε <;> simp [x₀]

theorem axis_pow (ε : Bool) (d : ℕ) :
    (X-1) * derivative ((x₀ ε : K[X])^d) - (d:K[X]) * x₀ ε ^ (d-1) = (d:K[X]) * x₀ ε ^ d := by
  cases d with
  | zero => simp
  | succ d =>
    rw [derivative_pow_succ,Nat.add_sub_cancel,pow_succ,C_add,C_1,C_eq_natCast,Nat.cast_succ]
    linear_combination ((d:K[X])+1) * (x₀ ε)^d * axis_derivative (K := K) ε

theorem z_pow (i : ℕ) :
    (X-1) * derivative ((X-1 : K[X])^i) = (i:K[X]) * (X-1)^i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [derivative_pow_succ,derivative_sub,derivative_X,derivative_one,
      C_add,C_1,C_eq_natCast,Nat.cast_succ,pow_succ]
    ring

theorem term_euler (ε : Bool) (hi : i ≤ d) (a : K) :
    (X-1) * derivative (term ε d i a) - termDx ε d i a = (d:K[X]) * term ε d i a := by
  unfold term termDx
  rw [derivative_mul,derivative_C_mul]
  have hd : ((d-i:ℕ) : K[X]) + (i : K[X]) = d := by
    rw [← Nat.cast_add,Nat.sub_add_cancel hi]
  linear_combination
    C a * (X-1)^i * axis_pow (K := K) ε (d-i) +
    C a * x₀ ε^(d-i) * z_pow (K := K) i +
    C a * x₀ ε^(d-i) * (X-1)^i * hd

theorem piece_euler (ε : Bool) (d : ℕ) (a : ℕ → K) :
    (X-1) * derivative (piece ε d a) - pieceDx ε d a = (d:K[X]) * piece ε d a := by
  rw [piece,pieceDx,map_sum,Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
  exact sum_congr rfl fun i hi => term_euler ε (Nat.le_of_lt_succ (mem_range.mp hi)) _

theorem euler {L H : ℕ → K} {S T : K[X]}
    (hS : S = piece ε (n+1) L + piece ε (n+2) H)
    (hT : T = pieceDx ε (n+1) L + pieceDx ε (n+2) H) :
    piece ε (n+1) L = T + ((n+2 : ℕ) : K[X]) * S - (X-1) * derivative S := by
  rw [hS,hT,map_add]
  have hL := piece_euler ε (n+1) L
  have hH := piece_euler ε (n+2) H
  push_cast at *
  linear_combination hL + hH

theorem slice_derivative (P : K[X][Y]) (j : ℕ) :
    derivative (slice P j) = slice (derivative P) j := by
  ext i
  rw [coeff_derivative,slice_coeff,slice_coeff,coeff_derivative,mul_add,mul_add,coeff_add,coeff_mul_natCast,mul_one,mul_one]

theorem slice_z (P : K[X][Y]) (j : ℕ) :
    (X-1) * slice P j = slice ((Y-1) * P) j := by
  rw [slice,slice,map_mul,map_sub,Bivariate.swap_Y,map_one,← C_1 (R := K[X]),← C_sub,coeff_C_mul]

theorem slice_add (P Q : K[X][Y]) (j : ℕ) :
    slice (P+Q) j = slice P j + slice Q j := by rw [slice,slice,slice,map_add,coeff_add]

theorem slice_sub (P Q : K[X][Y]) (j : ℕ) :
    slice (P-Q) j = slice P j - slice Q j := by rw [slice,slice,slice,map_sub,coeff_sub]

theorem slice_nat (P : K[X][Y]) (n j : ℕ) :
    (n : K[X]) * slice P j = slice ((n : K[X][Y]) * P) j := by
  rw [slice,slice,map_mul,map_natCast,coeff_natCast_mul]

def adjust (E J : K[X]) (n : ℕ) : K[X] :=
  E + ((n+2 : ℕ) : K[X]) * J * (1 + X)

theorem lower_adjust (E J : K[X]) (n : ℕ) (δ lam : K) (j : ℕ) :
    lower J (adjust E J n) n δ lam j =
    lower J E n δ lam j + ((n+2 : ℕ) : K[X]) * upper J n j -
      (X-1) * derivative (upper J n j) := by
  rw [lower_slice,lower_slice,upper,column,slice_derivative,slice_z,slice_nat,
    ← slice_add,← slice_sub]
  congr 1
  rw [adjust,map_add,map_mul,map_mul,map_natCast,map_add,map_one,derivative_C_mul,
    derivative_pow,derivative_add,derivative_X,derivative_C,show n+2-1 = n+1 by omega,C_eq_natCast]
  ring

end StanleyM3.Obstruction
