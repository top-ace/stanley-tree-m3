module
public import StanleyM3.Disjoint.OldMarks

/-! Evaluate geometric coefficients after differentiating in free marks.
The two encodings p₀, p₁ keep the parameters independent of the marks. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 HFT.High
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {a m n i j s c k w b : ℕ} {S : Finset ℕ} {F G : R}

def clearMarks : R →+* ℚ[X] :=
  MvPolynomial.eval₂Hom C fun i => if i=0 then X else if i=1 then 1 else 0

theorem clear_p (j : ℕ) :
    clearMarks (p j) = if j=0 then X else if j=1 then 1 else 0 := MvPolynomial.eval₂Hom_X' ..

theorem clear_high (hi : 1 < i) : clearMarks (p i) = 0 := by
  rw [clear_p,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem clear_decode (P : ℚ[X]) : clearMarks (decode P) = P := by
  induction P using Polynomial.induction_on' with
  | add F G hf hg => rw [map_add,map_add,hf,hg]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,decode_C,decode_X,map_mul,map_pow,clear_p]
    simp [clearMarks]

theorem clear_stamp (j : ℕ) (P : ℚ[X]) : clearMarks (stamp j P) = P := by
  rw [stamp,map_mul,map_pow,clear_decode,clear_p]
  simp

theorem clear_free (hS : ∀ i ∈ S, 1 < i) (F : R) :
    (free S F).map clearMarks = geom F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [free,moved,MvPolynomial.aeval_C,Polynomial.algebraMap_apply,
      Polynomial.map_C,geom,RingHom.comp_apply]
    simp [wt,algebraMap_apply,MvPolynomial.algebraMap_eq,barR,clearMarks]
  | add F G hf hg => rw [map_add,Polynomial.map_add,hf,hg,map_add]
  | mul_X F i hf =>
    rw [map_mul,Polynomial.map_mul,hf,free_p,map_mul,geom_p,Polynomial.map_add,
      Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,encode_p,
      map_mul,map_pow,clear_p,clear_p]
    split_ifs <;> simp_all [clear_high]

theorem clear_coeff (hS : ∀ i ∈ S, 1 < i) (F : R) (w : ℕ) :
    clearMarks ((free S F).coeff w) = (geom F).coeff w := by
  rw [← coeff_map,clear_free hS]

theorem free_pd (hi : i ∈ S) (hp : 1 < i) (F : R) (w : ℕ) :
    pderiv i ((free S F).coeff w) = (free S (pderiv i F)).coeff w := by
  induction F using MvPolynomial.induction_on generalizing w with
  | C c => cases w <;> simp [free,moved,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg => rw [map_add,coeff_add,map_add,hf,hg,map_add (pderiv i),map_add,coeff_add]
  | mul_X F j hf =>
    have he : pderiv i (encode (p j)) = 0 := by
      simp [encode_p,p,pderiv_X_of_ne (show 0 ≠ i by omega),
        pderiv_X_of_ne (show 1 ≠ i by omega)]
    change pderiv i ((free S (F*p j)).coeff w) = (free S (pderiv i (F*p j))).coeff w
    rw [map_mul,free_p,mul_add,coeff_add,map_add,pderiv_mul,map_add (free S),coeff_add,
      map_mul (free S),free_p,mul_add,coeff_add,← mul_assoc,← mul_assoc,coeff_mul_X_pow',
      coeff_mul_X_pow',coeff_mul_C,coeff_mul_C]
    have hu : pderiv i (if j ≤ w then (free S F).coeff (w-j) * encode (p j) else 0) =
        if j ≤ w then (free S (pderiv i F)).coeff (w-j) * encode (p j) else 0 := by
      split
      · rw [pderiv_mul,he,mul_zero,add_zero,hf]
      exact map_zero _
    rw [hu,add_assoc]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left hi,coeff_mul_C,coeff_mul_C,pderiv_mul,hf,p,pderiv_X_self,mul_one,mul_one]
    rw [show pderiv i (p j) = 0 from pderiv_X_of_ne hj,mul_zero,map_zero,coeff_zero,add_zero]
    congr 1
    split
    · rw [coeff_mul_C,coeff_mul_C,pderiv_mul,hf,
        show pderiv i (p j) = 0 from pderiv_X_of_ne hj,mul_zero,add_zero]
    rw [mul_zero,mul_zero,coeff_zero,map_zero]

theorem free_pd_iter (hi : i ∈ S) (hp : 1 < i) (F : R) (w m : ℕ) :
    pd i m ((free S F).coeff w) = (free S (pd i m F)).coeff w := by
  induction m with
  | zero => rfl
  | succ n ih => rw [pd_succ,ih,free_pd hi hp,pd_succ]

theorem clear_pd (hp : 1 < i) (F : R) (m : ℕ) :
    clearMarks (pd i m (p i ^ m * F)) = (m.factorial:ℚ[X]) * clearMarks F := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,pd_affine MvPolynomial.pderiv_one
      (show pderiv i (p i)=1 from pderiv_X_self i),map_add,map_mul,clear_high hp,zero_mul,
      zero_add,map_nsmul,one_mul,Nat.add_sub_cancel,ih,nsmul_eq_mul,Nat.factorial_succ,
      Nat.cast_mul,mul_assoc]

theorem clear_lower (hp : 1 < i) (F : R) (m : ℕ) :
    clearMarks (pd i m (p i ^ (m+1) * F)) = 0 := by
  rw [pow_succ,mul_assoc,clear_pd hp,map_mul,clear_high hp,zero_mul,mul_zero]

end StanleyM3.Disjoint
