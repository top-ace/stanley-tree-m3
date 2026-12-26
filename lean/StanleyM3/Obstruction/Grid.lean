module
public import StanleyM3.Obstruction.Monomial

/-! Extracting a fixed nonfree monomial and a fixed total degree in x,z
from the original ring. The bivariate result uses X=y=1+z, Y=x. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {w : Window} {ν : Exp} {d i : ℕ} {f g : R}

def rowPoly (w : Window) (ν : Exp) (f : R) (d : ℕ) : ℚ[X][Y] :=
  ∑ i ∈ range (d+1), C (C (pick w ν f d i)) * Y^(d-i) * C ((X-1)^i)

theorem row_eval (w : Window) (ν : Exp) (f : R) (d : ℕ) :
    (rowPoly w ν f d).eval (x₀ w.ε) = piece w.ε d (pick w ν f d) := by
  simp only [rowPoly,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,piece,term]

theorem row_deriv (w : Window) (ν : Exp) (f : R) (d : ℕ) :
    (derivative (rowPoly w ν f d)).eval (x₀ w.ε) = pieceDx w.ε d (pick w ν f d) := by
  simp only [rowPoly,map_sum,eval_finsetSum,pieceDx]
  refine sum_congr rfl fun i _ => ?_
  rw [derivative_mul,derivative_C, mul_zero,add_zero,derivative_C_mul,derivative_pow,
    derivative_X,mul_one,eval_mul,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X,eval_C,
    termDx]
  simp only [mul_assoc]

theorem row_const (w : Window) (ν : Exp) (f : R) :
    rowPoly w ν f 0 = C (C (f.coeff ν)) := by simp [rowPoly,pick_zero]

theorem row_add (w : Window) (ν : Exp) (f g : R) (d : ℕ) :
    rowPoly w ν (f+g) d = rowPoly w ν f d + rowPoly w ν g d := by
  simp only [rowPoly,pick_add,map_add,add_mul,sum_add_distrib]

theorem row_sub (w : Window) (ν : Exp) (f g : R) (d : ℕ) :
    rowPoly w ν (f-g) d = rowPoly w ν f d - rowPoly w ν g d := by
  simp only [rowPoly,pick_sub,map_sub,sub_mul,sum_sub_distrib]

theorem row_zero (h : ∀ i ≤ d, pick w ν f d i = 0) : rowPoly w ν f d = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)),map_zero,map_zero,zero_mul,zero_mul]

theorem row_mul_x_zero (hν : clean w ν) (f : R) : rowPoly w ν (f*p w.a) 0 = 0 := by
  apply row_zero
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi,pick_x_zero hν]

theorem row_mul_x (hν : clean w ν) (f : R) (d : ℕ) :
    rowPoly w ν (f*p w.a) (d+1) = rowPoly w ν f d * Y := by
  rw [rowPoly,rowPoly,sum_range_succ,pick_x_zero hν,map_zero,map_zero,zero_mul,zero_mul,
    add_zero,Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hh := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [pick_x w ν f hh,show d+1-i=d-i+1 by omega,pow_succ]
  ring

theorem row_mul_z_zero (hν : clean w ν) (f : R) : rowPoly w ν (f*p (w.a-w.k)) 0 = 0 := by
  apply row_zero
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi,pick_z_zero hν]

theorem row_mul_z (hν : clean w ν) (f : R) (d : ℕ) :
    rowPoly w ν (f*p (w.a-w.k)) (d+1) = rowPoly w ν f d * C (X-1) := by
  rw [rowPoly,rowPoly,sum_range_succ',pick_z_zero hν,map_zero,map_zero,zero_mul,zero_mul,
    add_zero,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [pick_z,Nat.add_sub_add_right,pow_succ,map_mul]
  simp only [mul_assoc]

/-- The constant plus the optional free mark. -/
def factor (w : Window) (ε : Bool) : R :=
  1 + if ε then p (w.a-w.k) else 0

def marker (ε : Bool) : ℚ[X][Y] := if ε then C (X-1) else 0

theorem row_factor_zero (hν : clean w ν) (f : R) (ε : Bool) :
    rowPoly w ν (f*factor w ε) 0 = rowPoly w ν f 0 := by
  cases ε <;> simp [factor,mul_add,row_add,row_mul_z_zero hν]

theorem row_factor (hν : clean w ν) (f : R) (d : ℕ) (ε : Bool) :
    rowPoly w ν (f*factor w ε) (d+1) =
      rowPoly w ν f (d+1) + rowPoly w ν f d * marker ε := by
  cases ε <;> simp [factor,marker,mul_add,row_add,row_mul_z hν]

theorem row_base_zero (hν : clean w ν) (f : R) :
    rowPoly w ν (f*(p w.a + factor w w.ε)) 0 = rowPoly w ν f 0 := by
  rw [mul_add,row_add,row_mul_x_zero hν,row_factor_zero hν,zero_add]

theorem row_base (hν : clean w ν) (f : R) (d : ℕ) :
    rowPoly w ν (f*(p w.a + factor w w.ε)) (d+1) =
      rowPoly w ν f (d+1) + rowPoly w ν f d * (Y + marker w.ε) := by
  rw [mul_add,row_add,row_mul_x hν,row_factor hν]
  ring

end StanleyM3.Obstruction
