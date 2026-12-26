module
public import StanleyM3.Connected.TwoRoots
public import StanleyM3.M3.Completion

/-! First and second derivatives at the geometric specialization. A q-fold
mark carries ξ^(eq). We keep the ordinary second derivative throughout,
so its coefficient is twice the quadratic Taylor coefficient. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
open MvPolynomial (pderiv pderiv_mul)

abbrev Bi := ℚ[X][X]
variable {P Q : Bi} {i j k a r e : ℕ} {F G : R} {f g : ℚ[X]}

theorem coeff_first_mul (h : X^i ∣ P) (k : X^j ∣ Q) :
    (P*Q).coeff (i+j) = P.coeff i * Q.coeff j := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (i,j) (by simp)]
  rintro ⟨b,c⟩ hb hne
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hb hne
  by_cases hbi : b < i
  · rw [X_pow_dvd_iff.mp h b hbi,zero_mul]
  rw [X_pow_dvd_iff.mp k c (by omega),mul_zero]

theorem coeff_first_left (h : X^i ∣ P) (Q : Bi) :
    (P*Q).coeff i = P.coeff i * Q.coeff 0 :=
  coeff_first_mul h (j := 0) (by simp)

theorem coeff_first_right (P : Bi) (h : X^i ∣ Q) :
    (P*Q).coeff i = P.coeff 0 * Q.coeff i := by
  rw [mul_comm,coeff_first_left h,mul_comm]

theorem dvd_step (h : X^i ∣ P) (hi : P.coeff i = 0) : X^(i+1) ∣ P := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rcases (show j ≤ i by omega).eq_or_lt with e|e
  · rw [e,hi]
  exact X_pow_dvd_iff.mp h j e

theorem dvd_lower (h : X^i ∣ P) (hle : j ≤ i) : X^j ∣ P :=
  dvd_trans (pow_dvd_pow X hle) h

theorem dvd_unit_cancel (h : X^i ∣ P*Q) (hQ : Q.coeff 0 = 1) : X^i ∣ P := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh := ih (dvd_lower h (Nat.le_succ _))
    apply dvd_step hh
    have he := X_pow_dvd_iff.mp h i (Nat.lt_succ_self _)
    rwa [coeff_first_left hh,hQ,mul_one] at he

structure At (P : Bi) (i : ℕ) (f : ℚ[X]) : Prop where
  low : X^i ∣ P
  value : P.coeff i = f

theorem At.mul (h : At P i f) (k : At Q j g) : At (P*Q) (i+j) (f*g) :=
  ⟨by rw [pow_add]; exact mul_dvd_mul h.low k.low,
   by rw [coeff_first_mul h.low k.low,h.value,k.value]⟩

theorem At.add (h : At P i f) (k : At Q i g) : At (P+Q) i (f+g) :=
  ⟨dvd_add h.low k.low,by rw [coeff_add,h.value,k.value]⟩

theorem At.neg (h : At P i f) : At (-P) i (-f) :=
  ⟨dvd_neg.mpr h.low,by rw [coeff_neg,h.value]⟩

theorem At.zero (P : Bi) : At P 0 (P.coeff 0) := ⟨by simp,rfl⟩

theorem pd_add (r q : ℕ) (F G : R) :
    pd r q (F+G) = pd r q F + pd r q G := by
  induction q with
  | zero => rfl
  | succ q ih => rw [pd_succ,ih,map_add,pd_succ,pd_succ]

def J (r e q : ℕ) : R →+ Bi where
  toFun F := X^(q*e) * xi (pd r q F)
  map_zero' := by simp
  map_add' F G := by rw [pd_add,map_add,mul_add]

theorem J_def (r e q : ℕ) (F : R) : J r e q F = X^(q*e) * xi (pd r q F) := rfl

@[simp] theorem J_zero (r e : ℕ) (F : R) : J r e 0 F = xi F := by simp [J_def]

theorem J_one (r e : ℕ) (F : R) : J r e 1 F = X^e * xi (pderiv r F) := by
  rw [J_def,one_mul,pd_succ,pd_zero]

theorem J_two (r e : ℕ) (F : R) : J r e 2 F = X^(e+e) * xi (pderiv r (pderiv r F)) := by
  rw [J_def,two_mul,pd_succ,pd_succ,pd_zero]

theorem J_one_mul (r e : ℕ) (F G : R) :
    J r e 1 (F*G) = J r e 1 F * xi G + xi F * J r e 1 G := by
  rw [J_one,pderiv_mul,map_add,map_mul,map_mul,J_one,J_one]
  ring

theorem J_two_mul (r e : ℕ) (F G : R) :
    J r e 2 (F*G) = J r e 2 F * xi G + 2 * (J r e 1 F * J r e 1 G) +
      xi F * J r e 2 G := by
  simp only [J_two,J_one,pderiv_mul,map_add,map_mul,pow_add]
  ring

theorem J_constant (he : 0 < e) {j : ℕ} (hj : 0 < j) (F : R) :
    (J r e j F).coeff 0 = 0 := by
  rw [J_def,coeff_X_pow_mul',ite_eq_right (not_le_of_gt (Nat.mul_pos hj he))]

theorem xi_zero (F : R) : (xi F).coeff 0 = C (MvPolynomial.constantCoeff F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [xi,wt,Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq,
      HFT.High.jet_C,HFT.High.barR]
  | add F G h k => rw [map_add,coeff_add,h,k,map_add,map_add]
  | mul_X F i _ =>
    rw [map_mul,xi_p,coeff_zero_eq_eval_zero,eval_mul,eval_mul,eval_X,zero_mul,mul_zero,
      map_mul,MvPolynomial.constantCoeff_X,mul_zero,map_zero]

theorem J_degree {q : ℕ} (hd : (wt F).natDegree ≤ a) (i : ℕ) (hi : a < i+q*r) :
    ((J r e q F).coeff k).coeff i = 0 := by
  rw [J_def,coeff_X_pow_mul']
  split
  · have h := pd_layer F r q (i+q*r)
    rw [ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,layer,
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),pd_zero_poly] at h
    rw [coeff_xi,← h,map_zero,coeff_zero]
  rw [coeff_zero]

end StanleyM3.Connected

