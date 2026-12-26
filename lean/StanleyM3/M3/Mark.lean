module
public import StanleyM3.M3.Window

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

/-- Give one variable a separate exponent. The coefficients still live in R. -/
def mark (a : ℕ) : R →ₐ[ℚ] R[X] :=
  MvPolynomial.aeval fun i => if i = a then X else C (p i)

@[simp] theorem mark_self (a : ℕ) : mark a (p a) = X := by simp [mark,p]

theorem mark_ne (h : i ≠ a) : mark a (p i) = C (p i) := by simp [mark,p,h]

theorem mark_eval (F b : R) : (mark a F).eval b = subst a b F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [mark,subst,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add _ _ h k => rw [map_add,eval_add,h,k,map_add]
  | mul_X F i h =>
    rw [map_mul,eval_mul,h,map_mul]
    by_cases hi : i = a
    · subst i; rw [mark_self,eval_X,subst_at]
    rw [mark_ne hi,eval_C,subst_ne _ hi]

theorem mark_low (h : Below a F) : mark a F = C F := by
  apply Polynomial.funext
  intro b
  rw [mark_eval,h.subst_eq,eval_C]

theorem mark_layer (F : R) (a n k : ℕ) :
    (mark a (layer F n)).coeff k =
      if a*k ≤ n then layer ((mark a F).coeff k) (n-a*k) else 0 := by
  induction F using MvPolynomial.induction_on generalizing n k with
  | C c =>
    cases k <;> cases n <;>
      simp [layer,wt,mark,algebraMap_apply,MvPolynomial.algebraMap_eq,coeff_C]
  | add F G h g =>
    rw [show layer (F+G) n = layer F n + layer G n by simp [layer],map_add,coeff_add,h,g]
    split <;> simp [layer]
  | mul_X F i ih =>
    rw [layer_mul_p,map_mul]
    by_cases hi : i = a
    · subst i
      rw [mark_self]
      cases k with
      | zero =>
        rw [coeff_mul_X_zero]
        split <;> simp [layer]
      | succ k =>
        rw [coeff_mul_X,Nat.mul_succ]
        split
        · rename_i hn
          rw [map_mul,mark_self,coeff_mul_X,ih]
          congr 1
          · exact propext (by omega)
          · congr 1; omega
        rename_i hn
        rw [map_zero,coeff_zero,ite_eq_right (by omega)]
    rw [mark_ne hi,coeff_mul_C]
    by_cases hn : i ≤ n
    · rw [ite_eq_left hn,map_mul,mark_ne hi,coeff_mul_C,ih]
      by_cases hh : a*k ≤ n
      · rw [ite_eq_left hh,layer_mul_p]
        split_ifs <;> first | omega | (congr 2; omega) | exact zero_mul _
      rw [ite_eq_right hh,ite_eq_right (by omega),zero_mul]
    rw [ite_eq_right hn,map_zero,coeff_zero]
    split
    · rw [layer_mul_p,ite_eq_right (by omega)]
    rfl

theorem layer_coeff (F : R) (a i j : ℕ) :
    layer ((mark a F).coeff j) i = (mark a (layer F (i+a*j))).coeff j := by
  rw [mark_layer,ite_eq_left (by omega),Nat.add_sub_cancel]

theorem Agree.marked (h : Agree n F G) (a j : ℕ) :
    Agree (n-a*j) ((mark a F).coeff j) ((mark a G).coeff j) := by
  intro i hi
  rw [layer_coeff,layer_coeff,h _ (by omega)]

theorem coeff_bound (h : (wt F).natDegree ≤ n) (hl : n < i+a*j) :
    layer ((mark a F).coeff j) i = 0 := by
  rw [layer_coeff,show layer F (i+a*j) = 0 from coeff_eq_zero_of_natDegree_lt (h.trans_lt hl),
    map_zero,coeff_zero]

end StanleyM3.M3
