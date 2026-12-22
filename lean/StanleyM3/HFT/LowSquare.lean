module
public import StanleyM3.HFT.Completion
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

def Over (H : IntermediateField K E) (P : E[X]) : Prop := ∀ i, P.coeff i ∈ H

variable {H : IntermediateField K E}
theorem Over.add (hp : Over H P) (hq : Over H Q) : Over H (P+Q) := by
  intro i
  rw [coeff_add]
  exact add_mem (hp _) (hq _)
theorem Over.sub (hp : Over H P) (hq : Over H Q) : Over H (P-Q) := by
  intro i
  rw [coeff_sub]
  exact sub_mem (hp _) (hq _)
theorem Over.mul (hp : Over H P) (hq : Over H Q) : Over H (P*Q) := by
  intro i
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hp _) (hq _)
theorem Over.const (hc : c ∈ H) : Over H (C c) := by
  intro i
  rw [coeff_C]
  split
  · exact hc
  exact zero_mem _
theorem Over.one (H : IntermediateField K E) : Over H 1 := by
  simpa using Over.const (one_mem H)

theorem square_step [CharZero E] (hd : P.natDegree = n) (hi : i < n)
    (hs : (P^2).coeff (i+n) ∈ H) (hh : ∀ k, i < k → P.coeff k ∈ H) :
    P.coeff i ∈ H := by
  have hm : (i,n) ∈ Finset.antidiagonal (i+n) := Finset.mem_antidiagonal.mpr rfl
  have hm' : (n,i) ∈ (Finset.antidiagonal (i+n)).erase (i,n) :=
    Finset.mem_erase.mpr ⟨by simp [hi.ne'],Finset.mem_antidiagonal.mpr (Nat.add_comm n i)⟩
  let S := ((Finset.antidiagonal (i+n)).erase (i,n)).erase (n,i)
  let b := ∑ a ∈ S, P.coeff a.1 * P.coeff a.2
  have hb : b ∈ H := by
    apply sum_mem
    rintro ⟨k,l⟩ ha
    simp only [S,Finset.mem_erase,Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at ha
    by_cases hk : n < k
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk),zero_mul]; exact zero_mem _
    by_cases hl : n < l
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hl),mul_zero]; exact zero_mem _
    exact mul_mem (hh k (by omega)) (hh l (by omega))
  have hn : P.coeff n ≠ 0 := by
    rw [← hd,← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree))
  have e : P.coeff i = ((P^2).coeff (i+n) - b) / (2 * P.coeff n) := by
    rw [sq,coeff_mul,← Finset.add_sum_erase _ _ hm,← Finset.add_sum_erase _ _ hm']
    change _ = (P.coeff i * P.coeff n + (P.coeff n * P.coeff i + b) - b) / _
    field_simp
    ring
  rw [e]
  exact div_mem (sub_mem hs hb) (mul_mem (by simpa only [one_add_one_eq_two] using add_mem (one_mem H) (one_mem H)) (hh _ hi))

/-- Descend the square root using only the coefficients at and above n. -/
theorem square_low [CharZero E] (hd : P.natDegree = n) (hc : P.leadingCoeff ∈ H)
    (hs : ∀ k, n ≤ k → (P^2).coeff k ∈ H) : Over H P := by
  have line (i : ℕ) (hi : i ≤ n) : ∀ k, i ≤ k → P.coeff k ∈ H := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro k hk
      rcases hk.eq_or_lt with e|e
      · rw [← e,← hd,← leadingCoeff]; exact hc
      rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt e)]; exact zero_mem _
    | of_succ i hi ih =>
      intro k hk
      rcases hk.eq_or_lt with e|e
      · rw [← e]
        exact square_step hd hi (hs _ (by omega)) ih
      exact ih k e
  exact fun k => line 0 (by omega) k (by omega)
end StanleyM3.HFT.Eliminate
