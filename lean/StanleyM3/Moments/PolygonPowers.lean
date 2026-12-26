module
public import StanleyM3.Moments.Ratios
public import Mathlib.Algebra.Algebra.Rat

/-! ## Quadratic weights and perturbed moments

This algebraic proof avoids a choice of real ordering. In degree n ≤ m
the difference of the n-th powers of s bᵢ ± αᵢ is zero below m. At m
it depends only on the quadratic coefficient of q. Taking s to be a
slope gives a common entry and so kills this last difference too. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Finset Polynomial
variable {K : Type*} [Field K] {m k n : ℕ} {b : Fin m → K} {q : K[X]}

theorem odd_moment (hb : Function.Injective b)
    (hq : q.natDegree ≤ 2) (he : ∀ i, q.eval (b i) = (alpha b i)^2)
    (hn : 2*k+1+n ≤ m) :
    ∑ i, alpha b i ^ (2*k+1) * b i ^ n =
      if 2*k+1+n = m then q.coeff 2 ^ k else 0 := by
  have hP : (q^k * X^n).natDegree ≤ k*2+n := by
    refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le k hq) ?_)
    rw [natDegree_X_pow]
  have hh := weighted_coeff hb (P := q^k * X^n) (by omega)
  have hl (i : Fin m) : alpha b i ^ (2*k+1) * b i ^ n =
      alpha b i * (q^k * X^n).eval (b i) := by
    rw [eval_mul,eval_pow,he i,eval_pow,eval_X,pow_succ,pow_mul]
    ring
  rw [sum_congr rfl (fun i _ => hl i),hh]
  split
  · rw [show m-1 = k*2+n by omega,coeff_mul_X_pow,coeff_pow_of_natDegree_le hq]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

def oddWeight (A : K) (k : ℕ) : K := if Even k then 0 else 2 * A^(k/2)

theorem oddWeight_even (A : K) (h : Even k) : oddWeight A k = 0 :=
  ite_eq_left h

theorem oddWeight_odd (A : K) (k : ℕ) : oddWeight A (2*k+1) = 2 * A^k := by
  rw [oddWeight,ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k,rfl⟩),show (2*k+1)/2 = k by omega]

theorem signed_moment (hb : Function.Injective b)
    (hq : q.natDegree ≤ 2) (he : ∀ i, q.eval (b i) = (alpha b i)^2)
    (hn : k+n ≤ m) :
    ∑ i, (alpha b i ^ k - (-alpha b i)^k) * b i ^ n =
      if k+n = m then oddWeight (q.coeff 2) k else 0 := by
  rcases Nat.even_or_odd k with hk|hk
  · simp [hk.neg_pow,oddWeight_even _ hk]
  obtain ⟨r,hr⟩ := hk
  subst k
  have hneg : Odd (2*r+1) := ⟨r,rfl⟩
  simp only [hneg.neg_pow,sub_neg_eq_add,← two_mul,mul_assoc,← mul_sum,oddWeight_odd]
  rw [odd_moment hb hq he hn]
  split <;> simp

/-- The final difference polynomial in the slope parameter. -/
def delta (m : ℕ) (A s : K) : K :=
  ∑ k ∈ range (m+1), oddWeight A k * s^(m-k) * (m.choose k : K)

theorem perturbed_power (hb : Function.Injective b)
    (hq : q.natDegree ≤ 2) (he : ∀ i, q.eval (b i) = (alpha b i)^2)
    (s : K) (hn : n ≤ m) :
    power (fun i => alpha b i + s * b i) n - power (fun i => -alpha b i + s * b i) n =
      if n = m then delta n (q.coeff 2) s else 0 := by
  simp only [power,add_pow,← sum_sub_distrib,← sub_mul,mul_pow]
  rw [Finset.sum_comm]
  have ht (k : ℕ) (hk : k ∈ range (n+1)) :
      ∑ i, (alpha b i ^ k - (-alpha b i)^k) * (s^(n-k) * b i^(n-k)) * (n.choose k : K) =
        (if n = m then oddWeight (q.coeff 2) k else 0) * s^(n-k) * (n.choose k : K) := by
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [← sum_mul]
    simp_rw [mul_comm (s^(n-k)),← mul_assoc,← sum_mul]
    rw [signed_moment hb hq he (by omega),Nat.add_sub_of_le hkn]
  rw [sum_congr rfl ht]
  split <;> simp [delta]

theorem delta_zero (hm : 0 < m) (s : K) : delta m 0 s = 2 * s^(m-1) * (m : K) := by
  rw [delta,sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · simp [oddWeight]
  intro j _ hj
  rcases Nat.even_or_odd j with he|⟨k,hk⟩
  · rw [oddWeight_even _ he,zero_mul,zero_mul]
  rw [hk,oddWeight_odd,zero_pow (by omega),mul_zero,zero_mul,zero_mul]

theorem mul_delta (m : ℕ) (t s : K) :
    t * delta m (t^2) s = (s+t)^m - (s-t)^m := by
  have hw (k : ℕ) : t * oddWeight (t^2) k = t^k - (-t)^k := by
    rcases Nat.even_or_odd k with he|⟨r,hk⟩
    · rw [oddWeight_even _ he,mul_zero,he.neg_pow,sub_self]
    have ho : Odd (2*r+1) := ⟨r,rfl⟩
    rw [hk,oddWeight_odd,ho.neg_pow,pow_succ t (2*r),pow_mul]
    ring
  rw [delta,mul_sum,add_comm s t,sub_eq_add_neg s t,add_comm s (-t),add_pow,add_pow,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [← sub_mul,← sub_mul,← mul_assoc,← mul_assoc,hw]

variable [CharZero K]

theorem delta_slope (hb : Function.Injective b) (hq : q.natDegree ≤ 2)
    (he : ∀ i, q.eval (b i) = (alpha b i)^2) {i j : Fin m} (hij : i ≠ j) :
    delta m (q.coeff 2) (slope b i j) = 0 := by
  let s := slope b i j
  have heq : alpha b i + s * b i = -alpha b j + s * b j := by
    have hs : s * (b j - b i) = alpha b i + alpha b j :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (hb.ne hij.symm))
    linear_combination -hs
  have hi : ∀ n < m, power (fun i => alpha b i + s*b i) n =
      power (fun i => -alpha b i + s*b i) n := by
    intro n hn
    exact sub_eq_zero.mp ((perturbed_power hb hq he s hn.le).trans (ite_eq_right hn.ne))
  have hl := perturbed_power hb hq he s (le_refl m)
  rw [ite_eq_left rfl,last_power_of_common hi (i := i) (k := j) heq,sub_self] at hl
  exact hl.symm

theorem quadratic_nonzero (hm : 3 ≤ m) (hb : Function.Injective b) (hq : q.natDegree ≤ 2)
    (he : ∀ i, q.eval (b i) = (alpha b i)^2) : q.coeff 2 ≠ 0 := by
  intro h
  have hs (i j : Fin m) (hij : i ≠ j) : alpha b i + alpha b j = 0 := by
    have hd := delta_slope hb hq he hij
    rw [h,delta_zero (by omega)] at hd
    have hz : slope b i j = 0 := by
      by_contra hn
      exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
        (Nat.cast_ne_zero.mpr (by omega))) hd
    exact (div_eq_zero_iff.mp hz).resolve_right (sub_ne_zero.mpr (hb.ne hij.symm))
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let k : Fin m := ⟨2,by omega⟩
  have hij := hs i j (fun h => by have he : (0 : ℕ) = 1 := congrArg Fin.val h; omega)
  have hik := hs i k (fun h => by have he : (0 : ℕ) = 2 := congrArg Fin.val h; omega)
  have hjk := hs j k (fun h => by have he : (1 : ℕ) = 2 := congrArg Fin.val h; omega)
  apply alpha_ne hb i
  linear_combination (hij + hik - hjk) / 2

end StanleyM3.Moments
