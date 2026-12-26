module
public import StanleyM3.Disjoint.Host

/-! Inverting the path kernel. The sum of the initial constant terms
is positive, so one of the last admissible coefficients is a unit.
The final inverse is a finite polynomial at the requested precision. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open HFT.High (barR)
variable {a m s c k d r i j n e : ℕ} {l h u v : Multiset RTree}
variable {x y w z : RTree} {F G : Series}
namespace Conv

def recover (p : List RTree) : Rows := totals * invRows (kernel p)

theorem recover_mul (p : List RTree) : recover p * kernel p = totals := by
  rw [recover,mul_assoc,inv_mul (kernel_zero _),mul_one]

theorem recover_identity (p : List RTree) (G : Rows) (i : ℕ) :
    (∑ j ∈ range (i+1), (PowerSeries.coeff j (recover p * G)).coeff 0 *
      (PowerSeries.coeff (i-j) (kernel p)).coeff 0) =
    ∑ j ∈ range (i+1), (PowerSeries.coeff j G).coeff 0 := by
  have he : (recover p * G) * kernel p = totals * G := by rw [mul_right_comm,recover_mul]
  have hh := congrArg (PowerSeries.coeff i) he
  rw [totals_mul,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hh
  exact show _ from by
    simpa only [finsetSum_coeff,Obstruction.mul_0] using congrArg (fun A : Series => A.coeff 0) hh

theorem rational_binary {A : ℚ[X]} (h : A = 0 ∨ A = 1) : headMap ℚ A = A := by
  rcases h with rfl|rfl <;> simp

def Binary (e : ℕ) (G : Rows) :=
  ∀ i < e, (PowerSeries.coeff i G).coeff 0 = 0 ∨ (PowerSeries.coeff i G).coeff 0 = 1

theorem recover_rational (p : List RTree) {G : Rows} (hg : Binary e G) (hi : i < e) :
    headMap ℚ ((PowerSeries.coeff i (recover p * G)).coeff 0) =
      (PowerSeries.coeff i (recover p * G)).coeff 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have he := recover_identity p G i
    rw [sum_range_succ,Nat.sub_self,kernel_zero,show (1:Series).coeff 0 = 1 by simp,mul_one] at he
    have ht := congrArg (headMap ℚ) he
    rw [map_add,map_sum,map_sum,
      sum_congr rfl (fun j (hj : j ∈ range i) => by
        rw [map_mul,ih j (mem_range.mp hj) ((mem_range.mp hj).trans hi),
          rational_binary (kernel_binary p (i-j))]),
      sum_congr rfl (fun j (hj : j ∈ range (i+1)) => rational_binary
        (hg j (by have := mem_range.mp hj; omega)))] at ht
    exact add_left_cancel (ht.trans he.symm)

theorem binary_pos {G : Rows} (hg : Binary e G) (hu : PowerSeries.coeff 0 G = 1)
    (he : 0 < e) : (∑ j ∈ range e, (PowerSeries.coeff j G).coeff 0) ≠ 0 := by
  have hp : 0 < (∑ j ∈ range e, (PowerSeries.coeff j G).coeff 0).coeff 0 := by
    rw [finsetSum_coeff]
    refine sum_pos' (fun i hi => ?_) ⟨0,mem_range.mpr he,by rw [hu]; simp⟩
    rcases hg i (mem_range.mp hi) with hh|hh <;> rw [hh] <;> simp
  intro hh
  rw [hh,coeff_zero] at hp
  exact lt_irrefl 0 hp

theorem good_coeff (p : List RTree) {G : Rows} (hg : Binary e G)
    (hu : PowerSeries.coeff 0 G = 1) (he : 0 < e) :
    ∃ n < e, e ≤ n+1+span p ∧
      ∃ b : ℚ, b ≠ 0 ∧ (PowerSeries.coeff n (recover p*G)).coeff 0 = C b := by
  by_contra! hn
  apply binary_pos hg hu he
  have hh := recover_identity p G (e-1)
  rw [Nat.sub_add_cancel he] at hh
  rw [← hh]
  refine sum_eq_zero fun n hne => ?_
  have ht := mem_range.mp hne
  by_cases hv : e ≤ n+1+span p
  · have hr := recover_rational p hg ht
    rw [headMap_eq] at hr
    have hz := not_not.mp fun h => hn n ht hv _ h hr.symm
    rw [← hr,hz,map_zero,zero_mul]
  rw [kernel_short p (by omega),mul_zero]

theorem unit_approx (n : ℕ) (h : F.coeff 0 = 1) :
    ∃ V : Series, Close n (V * F) 1 := by
  induction n with
  | zero => exact ⟨0,by simp [Close]⟩
  | succ n ih =>
    obtain ⟨V,hv⟩ := ih
    refine ⟨V + (1 - V*F),?_⟩
    have hd : X^n ∣ 1 - V*F := hv.symm
    have hu : X^1 ∣ F-1 := by rw [pow_one,X_dvd_iff,coeff_sub,h,show (1:Series).coeff 0 = 1 by simp,sub_self]
    rw [Close,show (V+(1-V*F))*F - 1 = (1-V*F)*(F-1) by ring,pow_succ]
    rw [pow_one] at hu
    exact mul_dvd_mul hd hu

theorem rational_approx (n : ℕ) {b : ℚ} (hb : b ≠ 0) (h : F.coeff 0 = C b) :
    ∃ V : Series, Close n (V * F) 1 := by
  have hp : (C (C b⁻¹) * F).coeff 0 = 1 := by
    rw [Obstruction.mul_0,coeff_C_zero,h,← map_mul,inv_mul_cancel₀ hb,map_one]
  obtain ⟨V,hv⟩ := unit_approx n hp
  exact ⟨V * C (C b⁻¹),by rwa [mul_assoc]⟩

end Conv
end StanleyM3.Disjoint
