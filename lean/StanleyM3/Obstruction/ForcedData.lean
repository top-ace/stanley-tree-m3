module
public import StanleyM3.Obstruction.FormsAtRoot

/-! Passing from the forced identities in the original ring to the two
forms in K[v][y]. The fixed coefficient of D₁ has no z dependence,
because its cost is one higher than that of J. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
open MvPolynomial (pderiv)
open scoped Polynomial.Bivariate

/-- The normalized leading diagonal, the next diagonal difference and
the identities at the root. All polynomials here live in the original ring. -/
structure Forced (w : Window) (c : ℕ → ℕ) (q : ℕ) (β δ lam : ℚ) (T J E : R) : Prop where
  signal : Signal w c (q + (w.n+2)) T
  beta : β ≠ 0
  nonzero : J ≠ 0
  first : Block w J
  second : Block w E
  grade : HasCost c q J
  next : HasCost c (q+1) E
  weights : ∀ ν : Exp, clean w ν → J.coeff ν ≠ 0 → 0 < orig ν ∧ orig ν < w.a
  value : subst w.a (-factor w w.ε) T = J * line w β ^ (w.n+2)
  deriv : subst w.a (-factor w w.ε) (pderiv w.a T) =
    E * line w β ^ (w.n+1) - J * quadratic w β δ lam * line w β ^ w.n

variable {w : Window} {c : ℕ → ℕ} {q j m : ℕ} {β δ lam : ℚ} {T J E : R} {ν : Exp}

theorem Forced.gather_value (h : Forced w c q β δ lam T J E) (ν : Exp) :
    (gather w β T).coeff ν = (gather w β J).coeff ν * (Y + C X)^(w.n+2) := by
  rw [← gather_subst w β T,h.value,map_mul,map_pow,gather_line w h.beta,← map_pow,
    mul_comm,MvPolynomial.coeff_C_mul,mul_comm]

theorem Forced.gather_deriv (h : Forced w c q β δ lam T J E) (ν : Exp) :
    (gather w β (pderiv w.a T)).coeff ν = (gather w β E).coeff ν * (Y+C X)^(w.n+1) -
      (gather w β J).coeff ν * (quad w.n δ lam).map C * (Y+C X)^w.n := by
  rw [← gather_subst w β (pderiv w.a T),h.deriv,map_sub,map_mul,map_mul,map_mul,
    map_pow,map_pow,gather_line w h.beta,gather_quadratic w h.beta,← map_pow,← map_pow,
    AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
  simp only [mul_comm (gather w β E),mul_comm (gather w β J),
    mul_comm (_ * gather w β J) (MvPolynomial.C _),MvPolynomial.coeff_C_mul]
  ring

theorem Forced.next_flat (h : Forced w c q β δ lam T J E)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = q) :
    (gather w β E).coeff ν = (flat w β ν E).map C :=
  h.second.flat_positive h.signal.unit h.next hν (m := m+1) (by omega) (by omega) β

theorem Forced.mark_value (h : Forced w c q β δ lam T J E)
    (hν : eligible w ν) (hm : Finsupp.weight c ν = q) :
    ((gather w β T).coeff ν).coeff (w.n+2) = (rootMap w J).coeff ν := by
  rw [h.gather_value,h.signal.unit.flat_zero h.grade hν hm,coeff_C_mul,
    coeff_X_add_C_pow,Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,one_mul,mul_one]

theorem Forced.mark_deriv (h : Forced w c q β δ lam T J E)
    (hν : eligible w ν) (hm : Finsupp.weight c ν = q) :
    ((gather w β (pderiv w.a T)).coeff ν).coeff (w.n+2) =
      C ((flat w β ν E).coeff 1) -
        C (((w.n+1:ℕ):ℚ)/2) * (rootMap w J).coeff ν := by
  have hd : (flat w β ν E).natDegree ≤ 1 :=
    h.second.flat_bound h.signal.unit h.next hν (by omega) _
  rw [h.gather_deriv,h.next_flat hν (m := 0) hm,h.signal.unit.flat_zero h.grade hν hm,coeff_sub,
    mul_assoc (C _),coeff_C_mul]
  have h₁ := end_column (n := w.n+1) hd
  have h₂ := end_column (n := w.n) (quad_bound w.n δ lam)
  rw [show 1+(w.n+1) = w.n+2 by omega] at h₁
  rw [show 2+w.n = w.n+2 by omega] at h₂
  rw [h₁,h₂,quad_two,mul_comm]

theorem original_end (w : Window) (ν : Exp) (m : ℕ) :
    original w ν m m = orig ν + w.r*m := by
  rw [original,Nat.sub_mul]
  have := Nat.mul_le_mul_right m w.kr.le
  omega

theorem Forced.no_mark (h : Forced w c q β δ lam T J E) (hp : Packing w)
    (hν : eligible w ν) (hm : Finsupp.weight c ν = q) :
    J.coeff (ν + Finsupp.single (w.a-w.k) 1) = 0 := by
  by_contra hn
  have ht := (h.first.onlyLow ν hν.1 hn).2
  have hw : w.k*(w.n+2) < original w ν (w.n+2) (w.n+2) := by
    rw [original_end]
    have := Nat.mul_lt_mul_of_pos_right w.kr (show 0 < w.n+2 by omega)
    omega
  have hd := h.first.degree hν.1
  have hb := h.signal.book hν (m := w.n+2) (by omega) h.beta hw
    (by rw [h.mark_value hν hm]; omega)
  rw [h.mark_value hν hm] at hb
  have he := independent_of_mark hp hb (by rw [original_end]; omega) hd (h.mark_deriv hν hm)
  apply hn
  rw [← h.first.linear hν.1,he,coeff_C,ite_eq_right (by decide)]

theorem Forced.flat (h : Forced w c q β δ lam T J E) (hp : Packing w)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = q) :
    (gather w β J).coeff ν = (Obstruction.flat w β ν J).map C := by
  rcases m.eq_zero_or_pos with rfl|hm'
  · rw [Obstruction.flat,h.signal.unit.flat_zero h.grade hν hm,h.first.root_value hν.1,
      h.no_mark hp hν hm,map_zero,zero_mul,add_zero,Polynomial.map_C,Polynomial.map_C,
      coe_evalRingHom,eval_C]
  exact h.first.flat_positive h.signal.unit h.grade hν hm hm' _

theorem original_add (w : Window) (ν : Exp) (m j n : ℕ) :
    original w ν (m+n) (j+n) = original w ν m j + w.r*n := by
  rw [original,original,Nat.mul_add,Nat.mul_add,Nat.sub_mul,Nat.sub_mul]
  have := Nat.mul_le_mul_right n w.kr.le
  omega

theorem Forced.limits (h : Forced w c q β δ lam T J E) (hν : eligible w ν)
    (hm : Finsupp.weight c ν + m = q) (hf : Obstruction.flat w β ν J ≠ 0) :
    0 < orig ν + w.k*m ∧ Band w (Obstruction.flat w β ν J) (original w ν (m+(w.n+2))) := by
  let b := (Obstruction.flat w β ν J).natDegree
  have hb : b ≤ m := h.first.flat_bound h.signal.unit h.grade hν hm _
  have he : (Obstruction.flat w β ν J).coeff b ≠ 0 := leadingCoeff_ne_zero.mpr hf
  rw [h.first.flat_coeff h.signal.unit h.grade hν hm,ite_eq_left hb] at he
  have hg := h.weights _ (hν.clean_tag (m-b) b) (right_ne_zero_of_mul he)
  rw [← original_tag w ν hb] at hg
  refine ⟨?_,original_step _ _ _,?_⟩
  · rcases m.eq_zero_or_pos with rfl|hm'
    · rw [Nat.eq_zero_of_le_zero hb,original,Nat.mul_zero,Nat.mul_zero,add_zero,add_zero] at hg
      simpa using hg.1
    exact Nat.add_pos_right _ (Nat.mul_pos w.pos hm')
  rw [original_add]
  exact Nat.add_lt_add_right hg.2 _

theorem Forced.books (h : Forced w c q β δ lam T J E) (hp : Packing w)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = q)
    (hf : Obstruction.flat w β ν J ≠ 0) (j : ℕ) :
    Book w (original w ν (m+(w.n+2)) j) (upper (Obstruction.flat w β ν J) w.n j)
      (lower (Obstruction.flat w β ν J) (Obstruction.flat w β ν E) w.n δ lam j) := by
  have hw : w.k*(w.n+2) < original w ν (m+(w.n+2)) j := by
    rw [original,Nat.mul_add w.k m (w.n+2)]
    have := (h.limits hν hm hf).1
    omega
  have hs : ((gather w β T).coeff ν).coeff j = upper (Obstruction.flat w β ν J) w.n j := by
    rw [h.gather_value,h.flat hp hν hm,column_swap,upper]
  have hr := h.signal.book hν (by omega) h.beta hw (by rw [hs]; exact column_bound _ _ _)
  rw [hs,h.gather_deriv,h.next_flat hν hm,h.flat hp hν hm,lower_swap] at hr
  exact hr

/-- The two forced identities at the actual free-mark substitution are
incompatible with the original cut window. -/
theorem Forced.impossible (h : Forced w c q β δ lam T J E) (hp : Packing w) : False := by
  have hn := h.signal.unit.gather_ne h.grade h.beta (h.first.root_ne h.nonzero)
  obtain ⟨ν,hν⟩ := MvPolynomial.ne_zero_iff.mp hn
  have he := gather_eligible hν
  have hm := Nat.add_sub_of_le (h.signal.unit.weight_le h.grade hν)
  have hf : Obstruction.flat w β ν J ≠ 0 := by
    intro hz
    rw [h.flat hp he hm,hz,Polynomial.map_zero] at hν
    exact hν rfl
  exact forced_obstruction (h.limits he hm hf).2 hp hf (h.books hp he hm hf)

end StanleyM3.Obstruction
