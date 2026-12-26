module
public import StanleyM3.Obstruction.Euler

/-! ## Truncation obstruction (Lemma truncate)

The input consists of the two forced forms for S and the x derivative
of T, together with the two homogeneous pieces left by the weight
interval. We count the cutoff from the weights and prove the required
truncation for each index, including zero coefficients. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] {N n W A k j i : ℕ} {ε : Bool}
variable {L H : ℕ → K} {S T : K[X]}

/-- The cutoff counts the eligible z-exponents of the lower degree.
Here A = a+s₀ and W is the original nonfree weight. -/
def cutoff (N A k W : ℕ) : ℕ := ((range N).filter fun i => A+k*i < W).card

theorem cutoff_le (N A k W : ℕ) : cutoff N A k W ≤ N :=
  (card_le_card (filter_subset _ _)).trans (card_range _).le

theorem cutoff_mono (N A k : ℕ) : Monotone (cutoff N A k) := by
  intro x y h
  exact card_le_card fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le h⟩

theorem cutoff_gt (hi : i < N) (h : A+k*i < W) : i < cutoff N A k W := by
  have hs : range (i+1) ⊆ (range N).filter fun j => A+k*j < W := by
    intro j hj
    have hj' : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
    exact mem_filter.mpr ⟨mem_range.mpr (hj'.trans_lt hi),
      (Nat.add_le_add_left (Nat.mul_le_mul_left k hj') _).trans_lt h⟩
  exact Nat.lt_of_succ_le ((card_range (i+1)).symm.le.trans (card_le_card hs))

theorem cutoff_upper (h : W ≤ A+k*i) : cutoff N A k W ≤ i := by
  refine (card_le_card (show ((range N).filter fun j => A+k*j < W) ⊆ range i from ?_)).trans
    (card_range _).le
  intro j hj
  exact mem_range.mpr (lt_of_not_ge fun he => (mem_filter.mp hj).2.not_ge
    (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k he) _)))

def LowSupport (n A k W : ℕ) (L : ℕ → K) : Prop :=
  ∀ i ≤ n+1, L i ≠ 0 → A+k*i < W

def HighSupport (n A k W : ℕ) (H : ℕ → K) : Prop :=
  ∀ i ≤ n+2, H i ≠ 0 → W ≤ A+k*i

theorem HighSupport.dvd (h : HighSupport n A k W H) (ε : Bool) :
    (X-1)^cutoff (n+2) A k W ∣ piece ε (n+2) H := by
  refine Finset.dvd_sum fun i hi => ?_
  by_cases hz : H i = 0
  · simp [term,hz]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (cutoff_upper
    (h i (Nat.le_of_lt_succ (mem_range.mp hi)) hz))) _

theorem LowSupport.dvd (h : LowSupport n A k W L) :
    X^(n+2-cutoff (n+2) A k W) ∣ piece true (n+1) L := by
  refine Finset.dvd_sum fun i hi => ?_
  by_cases hz : L i = 0
  · simp [term,hz]
  have hi' : i < n+2 := mem_range.mp hi
  have he := cutoff_gt hi' (h i (by omega) hz)
  unfold term
  refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
  rw [x₀,ite_eq_left rfl,neg_pow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

theorem LowSupport.degree (h : LowSupport n A k W L) :
    (piece false (n+1) L).degree < cutoff (n+2) A k W := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro j hj
  rw [piece,finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  by_cases hz : L i = 0
  · simp [term,hz]
  have hi' : i < n+2 := mem_range.mp hi
  have he := cutoff_gt hi' (h i (by omega) hz)
  apply coeff_eq_zero_of_natDegree_lt
  rw [term,show (x₀ false : K[X]) = C (-1) by simp [x₀],← map_pow,← map_mul]
  refine (natDegree_C_mul_le _ _).trans_lt ?_
  rw [natDegree_pow,← C_1,natDegree_X_sub_C,mul_one]
  exact he.trans_le hj

/-- S and Tₓ are evaluations of the same two homogeneous components.
Both support conditions follow directly from the original weight interval. -/
def TwoDegrees (ε : Bool) (n A k W : ℕ) (S T : K[X]) : Prop :=
  ∃ L H : ℕ → K, LowSupport n A k W L ∧ HighSupport n A k W H ∧
    S = piece ε (n+1) L + piece ε (n+2) H ∧
    T = pieceDx ε (n+1) L + pieceDx ε (n+2) H

theorem TwoDegrees.truncation (h : TwoDegrees ε n A k W S T) :
    Truncated ε (n+2) (cutoff (n+2) A k W) S
      (T + ((n+2:ℕ):K[X]) * S - (X-1) * derivative S) := by
  obtain ⟨L,H,hl,hh,hs,ht⟩ := h
  rw [← euler hs ht]
  refine ⟨cutoff_le ..,?_,fun he => by rw [he]; exact hl.degree,
    fun he => by rw [he]; exact hl.dvd⟩
  rw [hs,add_sub_cancel_left]
  exact hh.dvd ε

variable [CharZero K]

/-- Lemma truncate. The columns of the forced forms are taken after
P=1, v=βU. No degree, order or nonvanishing assumptions on D₁ are needed. -/
theorem truncate {J E : K[X]} {δ lam : K} {W : ℕ → ℕ} (hJ : J ≠ 0) (hm : Monotone W)
    (h : ∀ j, TwoDegrees ε n A k (W j) (upper J n j) (lower J E n δ lam j)) : False := by
  apply forms_impossible (D := adjust E J n) (n := n) (ε := ε) (δ := δ) (lam := lam)
    hJ ((cutoff_mono (n+2) A k).comp hm)
  intro j
  rw [lower_adjust]
  exact (h j).truncation

end StanleyM3.Obstruction
