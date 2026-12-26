module
public import StanleyM3.Many.Frozen

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}

def angles {ι : Type} (S : Finset ι) (s : ι → ℚ) :=
  ∏ j ∈ S, ((1:T)+X*C (s j))

theorem angles_zero {ι : Type} (S : Finset ι) (s : ι → ℚ) : (angles S s).coeff 0=1 := by
  simp [angles,coeff_zero_eq_eval_zero,eval_prod]

theorem angles_one {ι : Type} (S : Finset ι) (s : ι → ℚ) :
    (angles S s).coeff 1=∑ j ∈ S,s j := by
  induction S using Finset.induction_on with
  | empty => simp only [angles,prod_empty,sum_empty,coeff_one];norm_num
  | @insert j S hj ih =>
    have hh : angles (insert j S) s = angles S s + X*(C (s j)*angles S s) := by
      rw [angles,prod_insert hj,angles,add_mul,one_mul,mul_assoc]
    rw [hh,coeff_add,coeff_X_mul,coeff_C_mul,angles_zero,ih,sum_insert hj];ring

theorem angles_two {ι : Type} (S : Finset ι) (s : ι → ℚ) :
    2*(angles S s).coeff 2 = ((angles S s).coeff 1)^2 - ∑ j ∈ S,s j^2 := by
  induction S using Finset.induction_on with
  | empty => simp only [angles,prod_empty,sum_empty,coeff_one];norm_num
  | @insert j S hj ih =>
    have hh : angles (insert j S) s = angles S s + X*(C (s j)*angles S s) := by
      rw [angles,prod_insert hj,angles,add_mul,one_mul,mul_assoc]
    rw [hh,coeff_add,coeff_X_mul,coeff_C_mul,coeff_add,coeff_X_mul,coeff_C_mul,
      angles_zero,sum_insert hj]
    linear_combination ih

def fanPoly (s : Fin m → Fin m → ℚ) (i : Fin m) : T := X * angles (univ.erase i) (s i)

theorem fan_eval (s : Fin m → Fin m → ℚ) (i : Fin m) (b : ℚ) :
    (fanPoly s i).eval b = b*fan s 1 b i := by
  simp only [fanPoly,angles,fan,eval_prod,eval_mul,eval_X,eval_C,eval_add,eval_one]

theorem fan_zero {s : Fin m → Fin m → ℚ} (h₁ : (fanPoly s i).coeff 2=0)
    (h₂ : (fanPoly s i).coeff 3=0) (h : i ≠ j) : s i j=0 := by
  rw [fanPoly,coeff_X_mul] at h₁ h₂
  have hh := angles_two (univ.erase i) (s i)
  rw [h₁,h₂] at hh
  exact (sum_sq_eq_zero_iff _ (s i)).mp (by linarith) j (mem_erase.mpr ⟨h.symm,mem_univ _⟩)

end StanleyM3.Many
