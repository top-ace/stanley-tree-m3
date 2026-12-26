module
public import StanleyM3.Obstruction.Forms

/-! At a given v-index j put e = ℓⱼ. In the variable y = 1+z the
upper part is divisible by (y−1)^e. The lower part has degree < e for
ε = 0 and is divisible by y^(N−e) for ε = 1. The latter is exactly the
polynomial form of truncating in τ = (y−1)/y. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial
variable {K : Type*} [Field K] {j i d : ℕ} {P : K[X]}

structure Data (K : Type*) [Field K] where
  n : ℕ
  b : ℕ
  J : K[X]
  D : K[X]
  δ : K
  lam : K
  ε : Bool
  cut : ℕ → ℕ

def Data.S (p : Data K) (j : ℕ) := upper p.J p.n j
def Data.R (p : Data K) (j : ℕ) := lower p.J p.D p.n p.δ p.lam j

/-- The two displayed forms and their support separation, with N = n+2.
Neither a degree bound on D nor any ratio at its top is an assumption. -/
structure Separated (p : Data K) : Prop where
  degree : p.J.natDegree ≤ p.b
  first : p.J.coeff 0 ≠ 0
  last : p.J.coeff p.b ≠ 0
  mono : Monotone p.cut
  cap : ∀ j, p.cut j ≤ p.n+2
  high : ∀ j, (X - 1) ^ p.cut j ∣ p.S j - p.R j
  low₀ : p.ε = false → ∀ j, (p.R j).degree < p.cut j
  low₁ : p.ε = true → ∀ j, X ^ (p.n+2-p.cut j) ∣ p.R j

theorem zero_of_X_dvd (hd : X^d ∣ P) (hp : P.natDegree < d) : P = 0 := by
  by_contra hn
  exact hp.not_ge ((natDegree_X_pow d).symm.le.trans (natDegree_le_of_dvd hd hn))

theorem zero_of_translated_dvd (hd : (X-1)^d ∣ P) (hp : P.natDegree < d) : P = 0 := by
  by_contra hn
  have he := natDegree_le_of_dvd hd hn
  rw [natDegree_pow,← C_1,natDegree_X_sub_C,mul_one] at he
  exact hp.not_ge he

theorem low_vanish (hd : X^d ∣ P) (hi : i < d) : P.coeff i = 0 := by
  obtain ⟨Q,rfl⟩ := hd
  rw [coeff_X_pow_mul',ite_eq_right hi.not_ge]

theorem point_agree {S R : K[X]} (hd : (X-1)^d ∣ S-R) (he : 0 < d) :
    R.eval 1 = S.eval 1 := by
  obtain ⟨Q,hQ⟩ := hd
  have h := congrArg (eval 1) hQ
  rw [eval_sub,eval_mul,eval_pow,eval_sub,eval_X,eval_one,sub_self,zero_pow he.ne',
    zero_mul,sub_eq_zero] at h
  exact h.symm

theorem eval_at_one_zero_degree (h : P.natDegree ≤ 0) :
    P.eval 1 = P.coeff 0 := by
  rw [eval_eq_sum_range' (n := 1) (by omega)]
  simp

variable {p : Data K}

theorem Data.degree_R (p : Data K) (j : ℕ) : (p.R j).natDegree ≤ p.n+1 :=
  lower_bound ..

theorem Separated.cut_zero (h : Separated p) (he : p.cut j = 0) : p.R j = 0 := by
  cases hε : p.ε with
  | false =>
    have hd := h.low₀ hε j
    rw [he,degree_lt_iff_coeff_zero] at hd
    ext i
    rw [hd _ (Nat.zero_le _),coeff_zero]
  | true =>
    exact zero_of_X_dvd (h.low₁ hε j) (by have := p.degree_R j; omega)

theorem Separated.eval_one (h : Separated p) (he : 0 < p.cut j) :
    (p.R j).eval 1 = (p.S j).eval 1 := point_agree (h.high j) he

theorem Separated.cut_full (h : Separated p) (hj : (p.S j).natDegree ≤ i)
    (hr : (p.R j).natDegree ≤ i) (he : i < p.cut j) : p.R j = p.S j := by
  have hd : (p.S j - p.R j).natDegree < p.cut j :=
    (natDegree_sub_le _ _).trans_lt ((max_le hj hr).trans_lt he)
  exact (sub_eq_zero.mp (zero_of_translated_dvd (h.high j) hd)).symm

theorem Separated.low_coeff (h : Separated p) (hε : p.ε = true)
    (he : p.cut j + i < p.n+2) : (p.R j).coeff i = 0 :=
  low_vanish (h.low₁ hε j) (by omega)

theorem Separated.binary (h : Separated p) (hs : (p.S j).natDegree ≤ i)
    (hr : (p.R j).natDegree ≤ i) (hc : p.ε = false ∨ 2*i < p.n+2) :
    (p.R j).coeff i = 0 ∨ (p.R j).coeff i = (p.S j).coeff i := by
  rcases lt_or_ge i (p.cut j) with he|he
  · right; rw [h.cut_full hs hr he]
  left
  cases hε : p.ε with
  | false => exact (degree_lt_iff_coeff_zero _ _).mp (h.low₀ hε j) i he
  | true =>
    have := hc.resolve_left (by simp [hε])
    exact h.low_coeff hε (by omega)

/-- At the putative highest index of D(v)v^(N−1), a term above the total
degree of S would be a nonzero constant in y. Neither truncation permits it. -/
theorem Separated.degree_D (h : Separated p) : p.D.natDegree ≤ p.b+1 := by
  by_contra! hh
  let j := p.D.natDegree + (p.n+1)
  have hs : p.S j = 0 := column_zero h.degree (by unfold j; omega)
  have hz := column_zero (quad_product_bound h.degree p.n p.δ p.lam)
    (n := p.n) (j := j) (by unfold j; omega)
  have hr : p.R j = column p.D (p.n+1) j := by rw [Data.R,lower,hz,sub_zero]
  have hd : (p.R j).natDegree ≤ 0 := by
    rw [hr]
    exact column_diagonal le_rfl (by unfold j; omega)
  have hv : (p.R j).coeff 0 = p.D.leadingCoeff := by
    rw [hr,column_coeff,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    exact coeff_mul_X_pow _ _ _
  have hn : p.D ≠ 0 := ne_zero_of_natDegree_gt (show 0 < p.D.natDegree by omega)
  have hc : (p.R j).coeff 0 ≠ 0 := hv.trans_ne (leadingCoeff_ne_zero.mpr hn)
  apply hc
  rcases (p.cut j).eq_zero_or_pos with he|he
  · rw [h.cut_zero he,coeff_zero]
  rw [← eval_at_one_zero_degree hd,h.eval_one he,hs,eval_zero]

theorem Separated.degree_S_at (h : Separated p) (hj : p.b+p.n+2 ≤ j+i) :
    (p.S j).natDegree ≤ i :=
  column_diagonal h.degree (by omega)

theorem Separated.degree_R_at (h : Separated p) (hj : p.b+p.n+2 ≤ j+i) :
    (p.R j).natDegree ≤ i := by
  unfold Data.R lower
  exact (natDegree_sub_le _ _).trans
    (max_le (column_diagonal h.degree_D (by omega))
      (column_diagonal (quad_product_bound h.degree _ _ _) (by omega)))

end StanleyM3.Obstruction
