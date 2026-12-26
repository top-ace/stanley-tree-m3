module
public import StanleyM3.Obstruction.Three
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Polynomial.Div

/-! Removing the common lowest power of v without assuming that D(v)
has the same order as J(v). This follows from the separation itself. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial
variable {K : Type*} [Field K] {N n e j k : ℕ} {ε : Bool}
variable {S R J D : K[X]} {δ lam : K}

structure Truncated (ε : Bool) (N e : ℕ) (S R : K[X]) : Prop where
  bound : e ≤ N
  high : (X-1)^e ∣ S-R
  low₀ : ε = false → R.degree < e
  low₁ : ε = true → X^(N-e) ∣ R

theorem Truncated.vanish (h : Truncated ε N e S R) (hd : R.natDegree < N)
    (hs : S = 0) : R = 0 := by
  have hv := h.high
  rw [hs,zero_sub,dvd_neg] at hv
  by_contra hn
  cases he : ε with
  | false =>
    exact hn (zero_of_translated_dvd hv ((natDegree_lt_iff_degree_lt hn).mpr (h.low₀ he)))
  | true =>
    have hc : IsCoprime (X : K[X]) (X-1) := ⟨1,-1,by ring⟩
    have hpow : IsCoprime (X^(N-e) : K[X]) ((X-1)^e) := hc.pow
    have hh := natDegree_le_of_dvd (hpow.mul_dvd (h.low₁ he) hv) hn
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (by rw [← C_1]; exact X_sub_C_ne_zero _)),
      natDegree_X_pow,natDegree_pow,← C_1,natDegree_X_sub_C,mul_one,
      Nat.sub_add_cancel h.bound] at hh
    exact hd.not_ge hh

theorem column_shift (P : K[X]) (n k j : ℕ) :
    column (X^k*P) n (k+j) = column P n j := by
  ext i
  rw [column_coeff,column_coeff,mul_assoc,add_comm k j,coeff_X_pow_mul]

theorem column_below (h : X^k ∣ J) (n : ℕ) (hj : j < k) : column J n j = 0 := by
  ext i
  rw [column_coeff,low_vanish (dvd_mul_of_dvd_left h _) hj,zero_mul,coeff_zero]

theorem lower_top (J D : K[X]) (n : ℕ) (δ lam : K) (j : ℕ) :
    (lower J D n δ lam j).coeff (n+1) = D.coeff j := by
  rw [lower,coeff_sub,column_last,column_over _ _ (Nat.lt_succ_self _),sub_zero]

theorem lower_shift (J D : K[X]) (n k : ℕ) (δ lam : K) (j : ℕ) :
    lower (X^k*J) (X^k*D) n δ lam (k+j) = lower J D n δ lam j := by
  rw [lower,lower,column_shift,mul_assoc,column_shift]

theorem D_divisible (hJ : X^k ∣ J) {e : ℕ → ℕ}
    (ht : ∀ j, Truncated ε (n+2) (e j) (upper J n j) (lower J D n δ lam j)) :
    X^k ∣ D := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hz := (ht j).vanish ((lower_bound ..).trans_lt (Nat.lt_succ_self _))
    (column_below hJ _ hj)
  rw [← lower_top J D n δ lam j,hz,coeff_zero]

variable [CharZero K]

/-- The obstruction for the two forms of equation (twoforms), allowing
any common lowest power, any nonzero J and any polynomial D. -/
theorem forms_impossible (hJ : J ≠ 0) {e : ℕ → ℕ} (hm : Monotone e)
    (ht : ∀ j, Truncated ε (n+2) (e j) (upper J n j) (lower J D n δ lam j)) : False := by
  let k := J.natTrailingDegree
  have hv : X^k ∣ J := X_pow_dvd_iff.mpr fun _ hj => coeff_eq_zero_of_lt_natTrailingDegree hj
  obtain ⟨P,hP⟩ := hv
  obtain ⟨Q,hQ⟩ := D_divisible ⟨P,hP⟩ ht
  have hp : P.coeff 0 ≠ 0 := by
    have hk : J.coeff (0+k) ≠ 0 := by simpa [k] using coeff_natTrailingDegree_ne_zero.mpr hJ
    rwa [hP,coeff_X_pow_mul] at hk
  have hp' : P ≠ 0 := by intro hz; exact hp (by rw [hz,coeff_zero])
  have hall (j) : Truncated ε (n+2) (e (k+j)) (upper P n j) (lower P Q n δ lam j) := by
    have hj := ht (k+j)
    rw [hP,hQ,upper,column_shift,lower_shift] at hj
    exact hj
  let p : Data K := ⟨n,P.natDegree,P,Q,δ,lam,ε,fun j => e (k+j)⟩
  exact Separated.impossible (p := p)
    ⟨le_rfl,hp,leadingCoeff_ne_zero.mpr hp',
      fun _ _ hj => hm (Nat.add_le_add_left hj _),
      fun j => (hall j).bound,fun j => (hall j).high,
      fun he j => (hall j).low₀ he,fun he j => (hall j).low₁ he⟩

end StanleyM3.Obstruction
