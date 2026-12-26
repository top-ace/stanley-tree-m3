module
public import StanleyM3.Obstruction.Vanish

/-! The end coefficients in v force every relevant original nonfree
weight to lie in (s,2a). This is the two-degree assertion of §2. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] {w : Window} {W : ℕ → ℕ}
variable {S T J : K[X]} {n j : ℕ}

/-- The packing inequalities obtained from the last varying column. -/
structure Packing (w : Window) : Prop where
  total : w.r * (w.n+2) < w.a
  inside : w.ε = true → w.r * (w.n+2) < w.a-w.k

/-- For the fixed coefficient the original weight increases by r−k
each time a U replaces a P. The final inequality comes from wt J < a. -/
structure Band (w : Window) (J : K[X]) (W : ℕ → ℕ) : Prop where
  step : ∀ j, W (j+1) = W j + (w.r-w.k)
  top : W (J.natDegree+(w.n+2)) < w.a + w.r*(w.n+2)

theorem Band.mono (h : Band w J W) : Monotone W :=
  monotone_nat_of_le_succ fun j => by rw [h.step]; omega

theorem upper_first (J : K[X]) (n : ℕ) :
    (upper J n J.natTrailingDegree).coeff (n+2) = J.trailingCoeff :=
  column_last _ _ _

theorem upper_next_zero (J : K[X]) (n : ℕ) :
    (upper J n (J.natTrailingDegree+1)).coeff 0 = 0 := by
  rw [upper,column_coeff,Nat.sub_zero,coeff_mul_X_pow']
  split
  · rw [coeff_eq_zero_of_lt_natTrailingDegree (by omega),zero_mul]
  rw [zero_mul]

theorem upper_last_const (J : K[X]) (n : ℕ) :
    upper J n (J.natDegree+(n+2)) = C J.leadingCoeff := by
  have hd : (upper J n (J.natDegree+(n+2))).natDegree ≤ 0 :=
    column_diagonal le_rfl le_rfl
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)]
  rw [upper,column_coeff,Nat.sub_zero,coeff_mul_X_pow,Nat.choose_zero_right,Nat.cast_one,mul_one]
  rfl

theorem upper_range (h : upper J n j ≠ 0) :
    J.natTrailingDegree ≤ j ∧ j ≤ J.natDegree + (n+2) := by
  constructor
  · by_contra! hj
    exact h (column_below (X_pow_dvd_iff.mpr
      (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h)) _ hj)
  by_contra! hj
  exact h (column_zero le_rfl hj)

theorem no_constant (h : Book w j S T) (he : w.η = true) (hε : w.ε = true)
    (hj : j ≤ w.a+w.s) {c : K} (hc : c ≠ 0) (hs : S = C c) : False := by
  rcases le_or_gt j w.s with hz|hz
  · obtain ⟨d,hd,_⟩ := h.low hz
    have hv := congrArg (eval 0) hd
    simp [Window.weightBit,he,hs] at hv
    exact hc hv
  obtain ⟨i,hi,a,ha,h₁⟩ := h.single he hz hj (hs.trans_ne (C_ne_zero.mpr hc))
  rcases i.eq_zero_or_pos with rfl|hp
  · have hv := congrArg (eval 0) h₁
    simp [term,hs,x₀,hε] at hv
    exact hc hv
  have hv := congrArg (eval 1) h₁
  simp [term,hs,zero_pow hp.ne'] at hv
  exact hc hv

theorem no_mixed_power (h : Book w j S T) (he : w.η = true) (hε : w.ε = false)
    (hj : j ≤ w.a+w.s) (h₀ : S.coeff 0 = 0) (h₁ : S.coeff (w.n+1) ≠ 0) : False := by
  rcases le_or_gt j w.s with hz|hz
  · obtain ⟨d,hd,_⟩ := h.low hz
    apply h₁
    rw [hd,Window.weightBit,ite_eq_left he,coeff_C_mul_X_pow,ite_eq_right (by omega)]
  have hn : S ≠ 0 := by intro hh; exact h₁ (by rw [hh,coeff_zero])
  obtain ⟨i,_,a,ha,hi⟩ := h.single he hz hj hn
  rw [coeff_zero_eq_eval_zero,hi,term,eval_mul,eval_mul,eval_C,eval_pow,eval_pow,eval_sub,
    eval_X,eval_one,zero_sub,x₀,ite_eq_right (by simp [hε]),eval_neg,eval_one] at h₀
  exact (mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) h₀

variable [CharZero K]

theorem upper_next_nonzero (hJ : J ≠ 0) (n : ℕ) :
    (upper J n (J.natTrailingDegree+1)).coeff (n+1) ≠ 0 := by
  rw [upper,column_coeff,show n+2-(n+1)=1 by omega,coeff_mul_X_pow,
    Nat.choose_succ_self_right]
  exact mul_ne_zero (coeff_natTrailingDegree_ne_zero.mpr hJ) (Nat.cast_ne_zero.mpr (by omega))

theorem Band.first_large (h : Band w J W) (hp : Packing w) (hJ : J ≠ 0)
    {T : ℕ → K[X]} (hb : ∀ j, Book w (W j) (upper J w.n j) (T j)) :
    w.s < W J.natTrailingDegree := by
  by_contra! hs
  cases he : w.η with
  | false =>
    obtain ⟨c,hc,_⟩ := (hb _).low hs
    have hh := upper_first J w.n
    rw [hc,Window.weightBit,ite_eq_right (by simp [he]),one_pow,mul_one,
      coeff_C,ite_eq_right (by omega)] at hh
    exact (trailingCoeff_ne_zero.mpr hJ) hh.symm
  | true =>
    cases hε : w.ε with
    | true =>
      have hz := hp.inside hε
      have ht := h.top
      exact no_constant (hb _) he hε (by have := w.extra he; omega)
        (leadingCoeff_ne_zero.mpr hJ) (upper_last_const J w.n)
    | false =>
      have hr := w.ra
      exact no_mixed_power (hb _) he hε (by rw [h.step]; omega)
        (upper_next_zero J w.n) (upper_next_nonzero hJ w.n)

/-- The two adjacent degrees, including all the zero columns outside
the support of S. -/
theorem twodeg (h : Band w J W) (hp : Packing w) (hJ : J ≠ 0)
    {T : ℕ → K[X]} (hb : ∀ j, Book w (W j) (upper J w.n j) (T j)) (j : ℕ) :
    TwoDegrees w.ε w.n (w.a+w.s₀) w.k (W j) (upper J w.n j) (T j) := by
  by_cases hz : upper J w.n j = 0
  · rw [hz,(hb j).zero hz]
    exact twoDegrees_zero ..
  obtain ⟨hl,hu⟩ := upper_range hz
  refine (hb j).twoDegrees ((h.first_large hp hJ hb).trans_le (h.mono hl))
    ((h.mono hu).trans_lt (h.top.trans_le ?_))
  have := hp.total
  omega

theorem forced_obstruction (h : Band w J W) (hp : Packing w) (hJ : J ≠ 0)
    {E : K[X]} {δ lam : K}
    (hb : ∀ j, Book w (W j) (upper J w.n j) (lower J E w.n δ lam j)) : False :=
  truncate hJ h.mono (twodeg h hp hJ hb)

end StanleyM3.Obstruction
