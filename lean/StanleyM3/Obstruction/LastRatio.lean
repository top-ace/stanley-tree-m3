module
public import StanleyM3.Obstruction.LinearMark

/-! At either selected monomial the evaluated upper form is a single
power of y. Coprimality of y and y−1 gives the binary alternatives for
its top coefficient, avoiding a formal change of variables to τ. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] {w : Window} {W d n e N : ℕ} {ε : Bool}
variable {S T R : K[X]} {c : K}

theorem eulerPart_bound (n : ℕ) (hs : S.natDegree ≤ d) (ht : T.natDegree ≤ d) :
    (eulerPart n S T).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [eulerPart_top n T (hs.trans hj.le),coeff_eq_zero_of_natDegree_lt (ht.trans_lt hj),
    coeff_eq_zero_of_natDegree_lt (hs.trans_lt hj),mul_zero,add_zero]

theorem Truncated.pure_binary (h : Truncated ε N e S R) (hs : S = C c * X^d)
    (hd : d < N) (hr : R.natDegree ≤ d) : R.coeff d = 0 ∨ R.coeff d = c := by
  have hs' : S.natDegree ≤ d := by rw [hs]; exact natDegree_C_mul_X_pow_le _ _
  have hdiff := (natDegree_sub_le _ _).trans (max_le hs' hr)
  suffices R.coeff d = 0 ∨ S - R = 0 by
    refine this.imp_right fun he => ?_
    rw [← sub_eq_zero.mp he,hs,coeff_C_mul_X_pow,ite_eq_left rfl]
  cases he : ε with
  | false =>
    rcases le_or_gt e d with h₀|h₀
    · exact .inl ((degree_lt_iff_coeff_zero _ _).mp (h.low₀ he) d h₀)
    exact .inr (zero_of_translated_dvd h.high (hdiff.trans_lt h₀))
  | true =>
    rcases lt_or_ge d (N-e) with h₀|h₀
    · exact .inl (low_vanish (h.low₁ he) h₀)
    right
    have hv : X^(N-e) ∣ S := by rw [hs]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ h₀) _
    have hc : IsCoprime (X : K[X]) (X-1) := ⟨1,-1,by ring⟩
    have hpow : IsCoprime (X^(N-e) : K[X]) ((X-1)^e) := hc.pow
    by_contra hn
    have hdeg := natDegree_le_of_dvd (hpow.mul_dvd (dvd_sub hv (h.low₁ he)) h.high) hn
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (by rw [← C_1]; exact X_sub_C_ne_zero _)),
      natDegree_X_pow,natDegree_pow,← C_1,natDegree_X_sub_C,mul_one,Nat.sub_add_cancel h.bound] at hdeg
    exact (hdiff.trans_lt hd).not_ge hdeg

theorem Book.binary (h : Book w W S T) (hw : w.s < W) (hw' : W < 2*w.a)
    (hs : S = C c * X^d) (hd : d < w.n+2) (ht : T.natDegree ≤ d) :
    (eulerPart w.n S T).coeff d = 0 ∨ (eulerPart w.n S T).coeff d = c := by
  have hS : S.natDegree ≤ d := by rw [hs]; exact natDegree_C_mul_X_pow_le _ _
  exact (h.twoDegrees hw hw').truncation.pure_binary hs hd (eulerPart_bound _ hS ht)

theorem Book.early_cut (h : Book w W S T) (hw : w.s < W) (hw' : W < 2*w.a)
    (hW : W ≤ w.a+w.k) (hn : 0 < w.n) :
    (eulerPart w.n S T).coeff w.n = 0 := by
  have ht := (h.twoDegrees hw hw').truncation
  have hc : cutoff (w.n+2) (w.a+w.s₀) w.k W ≤ 1 :=
    cutoff_upper (by rw [Nat.mul_one]; omega)
  cases he : w.ε with
  | false =>
    exact (degree_lt_iff_coeff_zero _ _).mp (ht.low₀ he) w.n (by omega)
  | true => exact low_vanish (ht.low₁ he) (by omega)

variable [CharZero K]

/-- h=2, the case of a nonzero affine slope β. -/
theorem last_two_impossible (h : Book w W S T) (hw : W < 2*w.a)
    (hc : c ≠ 0) (hs : S = C c * X^(w.n+1)) (ht : T.natDegree ≤ w.n+1)
    (hr : ((w.n:K)+2)*T.coeff (w.n+1) = -c) : False := by
  have hs' : S.natDegree ≤ w.n+1 := by rw [hs]; exact natDegree_C_mul_X_pow_le _ _
  have hv : S.coeff (w.n+1) = c := by rw [hs,coeff_C_mul_X_pow,ite_eq_left rfl]
  have hh : w.s < W := by
    by_contra! hh
    exact hc (hv.symm.trans (h.low_coeff_zero hh (by omega) (by omega)))
  have hR : ((w.n:K)+2) * (eulerPart w.n S T).coeff (w.n+1) = ((w.n:K)+1)*c := by
    rw [eulerPart_top _ _ hs',hv]
    push_cast
    linear_combination hr
  rcases h.binary hh hw hs (by omega) ht with hz|hz
  · rw [hz,mul_zero] at hR
    exact (mul_ne_zero (by exact_mod_cast (show w.n+1 ≠ 0 by omega)) hc) hR.symm
  rw [hz] at hR
  apply hc
  linear_combination hR

/-- h=3, including the exceptional m=4 where W−k < a rules out the
linear lower coefficient even though the numerical ratio is one. -/
theorem last_three_impossible (h : Book w W S T) (hw : W < 2*w.a)
    (hsmall : w.n = 1 → W ≤ w.a+w.k)
    (hc : c ≠ 0) (hs : S = C c * X^w.n) (ht : T.natDegree ≤ w.n)
    (hr : ((w.n:K)+2)*T.coeff w.n = -3*c) : False := by
  have hs' : S.natDegree ≤ w.n := by rw [hs]; exact natDegree_C_mul_X_pow_le _ _
  have hv : S.coeff w.n = c := by rw [hs,coeff_C_mul_X_pow,ite_eq_left rfl]
  have hh : w.s < W := by
    by_contra! hh
    by_cases hn : w.n = 0
    · obtain ⟨d,hd,hT⟩ := h.low hh
      rw [hn] at hv hr
      cases he : w.η with
      | true =>
        rw [hd,Window.weightBit,ite_eq_left he,coeff_C_mul_X_pow,ite_eq_right (by omega)] at hv
        exact hc hv.symm
      | false =>
        apply hc
        rw [hd,Window.weightBit,ite_eq_right (by simp [he]),one_pow,mul_one,coeff_C_zero] at hv
        rw [hT,hn,Window.weightBit,ite_eq_right (by simp [he]),one_pow,mul_one,hv] at hr
        norm_num [coeff_mul_C] at hr
        linear_combination hr / 3
    exact hc (hv.symm.trans (h.low_coeff_zero hh (by omega) (by omega)))
  have hR : ((w.n:K)+2) * (eulerPart w.n S T).coeff w.n = (2*(w.n:K)+1)*c := by
    rw [eulerPart_top _ _ hs',hv]
    push_cast
    linear_combination hr
  rcases h.binary hh hw hs (by omega) ht with hz|hz
  · rw [hz,mul_zero] at hR
    exact (mul_ne_zero (by exact_mod_cast (show 2*w.n+1 ≠ 0 by omega)) hc) hR.symm
  rw [hz] at hR
  have hm : w.n = 1 := by
    have he : ((w.n:K)-1)*c = 0 := by linear_combination -hR
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hc)
  exact hc (hz.symm.trans (h.early_cut hh hw (hsmall hm) (by omega)))

end StanleyM3.Obstruction
