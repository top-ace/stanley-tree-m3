module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace StanleyM3.HFT
open Nat

theorem phi3 : totient 3 = 2 := totient_prime prime_three
theorem phi6 : totient 6 = 2 := (totient_two_mul_of_odd (show Odd 3 by decide)).trans phi3
theorem phi8 : totient 8 = 4 := totient_prime_pow_succ prime_two 2
theorem phi24 : totient 24 = 8 := by
  rw [show 24 = 8*3 by rfl,totient_mul (by decide),phi8,phi3]

/-- On odd integers the only exceptions to φ² ≥ 2n are 1 and 3. -/
theorem odd_phi (n : ℕ) (ho : Odd n) :
    n ≤ n.totient ^ 2 ∧ (n = 1 ∨ n = 3 ∨ 2*n ≤ n.totient ^ 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 1
    · subst n; simp
    obtain ⟨p,hp,m,rfl⟩ := exists_prime_and_dvd hn
    obtain ⟨op,om⟩ := Nat.odd_mul.mp ho
    have pm : 0 < m := by rw [odd_iff] at om; omega
    have mp : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pm
    obtain ⟨hm,hmm⟩ := ih m mp om
    have hz : p.totient^2 * m.totient^2 ≤ (p*m).totient^2 := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (totient_super_multiplicative p m) _
    rw [totient_prime hp] at hz
    have hp3 := hp.odd_iff.mp op
    by_cases h3 : p = 3
    · subst p
      rcases hmm with h|h|h
      · subst m; norm_num [phi3]
      · subst m
        have h9 : totient 9 = 6 := totient_prime_pow_succ prime_three 1
        norm_num [h9]
      · norm_num at hz
        exact ⟨by omega,Or.inr (Or.inr (by omega))⟩
    have hp5 : 5 ≤ p := by rw [odd_iff] at op; omega
    have hl : 2*p ≤ (p-1)^2 := by
      have hx : p = p-1+1 := by omega
      have hy : 4 ≤ p-1 := by omega
      nlinarith
    have hi := (Nat.mul_le_mul hl hm).trans hz
    rw [mul_assoc] at hi
    exact ⟨by omega,Or.inr (Or.inr hi)⟩

theorem half_phi (n : ℕ) : n ≤ 2*n.totient^2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : Even n
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      by_cases hm : Even m
      · rw [totient_two_mul_of_even hm,mul_pow]
        by_cases hz : m = 0
        · subst m; simp
        have := ih m (by omega)
        norm_num
        omega
      · have h := Nat.not_even_iff_odd.mp hm
        rw [totient_two_mul_of_odd h]
        exact Nat.mul_le_mul_left _ (odd_phi m h).1
    · have := (odd_phi n (Nat.not_even_iff_odd.mp he)).1
      omega

theorem phi_screen {M : ℕ} (h : 1 < M)
    (hs : M.totient ^ 2 < M ∨ 8 ∣ M ∧ M.totient ^ 2 < 4*M) :
    M = 2 ∨ M = 6 ∨ M = 8 ∨ M = 24 := by
  rcases hs with h1|⟨⟨m,rfl⟩,h1⟩
  · by_cases he : Even M
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      by_cases hm : Even m
      · rw [totient_two_mul_of_even hm,mul_pow] at h1
        norm_num at h1
        have := half_phi m
        omega
      · have ho := Nat.not_even_iff_odd.mp hm
        rw [totient_two_mul_of_odd ho] at h1
        have := (odd_phi m ho).2
        omega
    · exact (h1.not_ge (odd_phi M (Nat.not_even_iff_odd.mp he)).1).elim
  · by_cases hm : Even m
    · have hm2 : Even (2*m) := even_iff_two_dvd.mpr (dvd_mul_right _ _)
      have hm4 : Even (2*(2*m)) := even_iff_two_dvd.mpr (dvd_mul_right _ _)
      rw [show 8*m = 2*(2*(2*m)) by omega,totient_two_mul_of_even hm4,
        totient_two_mul_of_even hm2,totient_two_mul_of_even hm] at h1
      nlinarith [half_phi m]
    · have ho := Nat.not_even_iff_odd.mp hm
      have hz := Nat.pow_le_pow_left (totient_super_multiplicative 8 m) 2
      rw [phi8,mul_pow] at hz
      norm_num at hz
      have := (odd_phi m ho).2
      omega

end StanleyM3.HFT
