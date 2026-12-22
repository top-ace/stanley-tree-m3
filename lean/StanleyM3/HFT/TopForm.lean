module
public import StanleyM3.HFT.CoefficientBox

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

def roof (p n : ℕ) (P : K[X][X]) : K[X] :=
  ∑ i ∈ Finset.range (P.natDegree+1), C ((P.coeff i).coeff (n-p*i))*X^i

theorem roof_coeff (p n : ℕ) (P : K[X][X]) (i : ℕ) :
    (roof p n P).coeff i = (P.coeff i).coeff (n-p*i) := by
  unfold roof
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  · rename_i hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),coeff_zero]

theorem roof_bound (p n : ℕ) (P : K[X][X]) :
    (roof p n P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [roof_coeff,coeff_eq_zero_of_natDegree_lt hi,coeff_zero]

theorem roof_monic (p : ℕ) (hm : P.Monic) :
    (roof p (p*P.natDegree) P).Monic ∧
    (roof p (p*P.natDegree) P).natDegree = P.natDegree := by
  have he : (roof p (p*P.natDegree) P).coeff P.natDegree = 1 := by
    rw [roof_coeff,← leadingCoeff,hm.leadingCoeff,Nat.sub_self]; simp
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ (roof_bound ..) he,
    natDegree_eq_of_le_of_coeff_ne_zero (roof_bound ..) (he ▸ one_ne_zero)⟩

theorem single_lead (hw : Place.Base K w) (ht : 1 < w t) {F : K[X]}
    (h : F.natDegree ≤ n) :
    w (aeval t F - algebraMap K E (F.coeff n) * t^n) < w t^n := by
  have hp := pow_pos (zero_lt_one.trans ht) n
  by_cases hf : F = 0
  · simpa [hf] using hp
  rcases h.eq_or_lt with e | e
  · subst n
    have he := congrArg (aeval t) (eraseLead_add_C_mul_X_pow F)
    rw [map_add,map_mul,aeval_C,map_pow,aeval_X] at he
    rw [← leadingCoeff,← eq_sub_iff_add_eq.mpr he]
    by_cases hz : F.eraseLead = 0
    · rw [hz,map_zero,map_zero]; exact hp
    have hn : 0 < F.natDegree := by
      by_contra! h0
      apply hz
      have h' := eraseLead_add_C_mul_X_pow F
      rw [Nat.eq_zero_of_le_zero h0,pow_zero,mul_one,leadingCoeff,
        Nat.eq_zero_of_le_zero h0,← eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)] at h'
      exact add_right_cancel (h'.trans (zero_add _).symm)
    rw [hw.large ht hz]
    exact pow_lt_pow_right₀ ht (F.eraseLead_natDegree_le.trans_lt (by omega))
  rw [coeff_eq_zero_of_natDegree_lt e,map_zero,zero_mul,sub_zero,hw.large ht hf]
  exact pow_lt_pow_right₀ ht e

theorem approx_pow {c : Γ} (hc : 0 < c) (ha : w a ≤ c) (hu : w (u-a) < c) (i : ℕ) :
    w (u^i-a^i) < c^i := by
  have hv : w u ≤ c := by
    rw [← sub_add_cancel u a]
    exact (w.map_add _ _).trans (max_le hu.le ha)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show u^(i+1)-a^(i+1) = u*(u^i-a^i)+(u-a)*a^i by ring,pow_succ']
    apply (w.map_add _ _).trans_lt
    rw [map_mul,map_mul,map_pow]
    exact max_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hv zero_le)
      (mul_lt_mul_of_pos_left ih hc)) (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le ha i) zero_le)
          (mul_lt_mul_of_pos_right hu (pow_pos hc _)))

theorem approx_mul {c b : Γ} {v : E} (hc : 0 < c) (hb : 0 < b) (ha : w a ≤ c) (hz : w z ≤ b)
    (hu : w (u-a) < c) (hv : w (v-z) < b) : w (u*v-a*z) < c*b := by
  have hh : w u ≤ c := by
    rw [← sub_add_cancel u a]
    exact (w.map_add _ _).trans (max_le hu.le ha)
  rw [show u*v-a*z = u*(v-z)+(u-a)*z by ring]
  apply (w.map_add _ _).trans_lt
  rw [map_mul,map_mul]
  exact max_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh zero_le)
    (mul_lt_mul_of_pos_left hv hc)) (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hz zero_le) (mul_lt_mul_of_pos_right hu hb))

end StanleyM3.HFT.Low
