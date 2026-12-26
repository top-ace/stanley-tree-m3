module
public import StanleyM3.Connected.Reconstruction
public import Mathlib.RingTheory.PowerSeries.Order

/-! Formal roots of attached branches. The equation is contracting because
each term for a root-containing set has positive size. Successive iteration
therefore fixes one more coefficient at every step. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree

abbrev Ser := PowerSeries ℚ

def pull (z : Ser) : ℚ[X] →+* Ser := eval₂RingHom PowerSeries.C z

/-- Evaluate the boundary variable at z and the size variable at the
formal parameter y. -/
def sample (z : Ser) : ℚ[X][X] →+* Ser := eval₂RingHom (pull z) PowerSeries.X

theorem pull_X (z : Ser) : pull z X = z := eval₂_X _ _
theorem pull_C (z : Ser) (c : ℚ) : pull z (C c) = PowerSeries.C c := eval₂_C _ _
theorem sample_X (z : Ser) : sample z X = PowerSeries.X := eval₂_X _ _
theorem sample_C (z : Ser) (f : ℚ[X]) : sample z (C f) = pull z f := eval₂_C _ _
theorem sample_monomial (z : Ser) (i : ℕ) (f : ℚ[X]) :
    sample z (monomial i f) = pull z f * PowerSeries.X ^ i := eval₂_monomial _ _

theorem sample_diff (z w : Ser) (F : ℚ[X][X]) :
    z-w ∣ sample z F - sample w F := by
  induction F using Polynomial.induction_on' with
  | add F G h k =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add h k
  | monomial i f =>
    rw [sample_monomial,sample_monomial,← sub_mul]
    apply dvd_mul_of_dvd_left
    have h := sub_dvd_eval_sub z w (f.map PowerSeries.C)
    rw [eval_map,eval_map] at h
    exact h

theorem sample_zero (F : ℚ[X][X]) :
    sample 0 F = pull PowerSeries.X (F.map (evalRingHom (0:ℚ))) := by
  induction F using Polynomial.induction_on' with
  | add F G h k => rw [map_add,Polynomial.map_add,map_add,h,k]
  | monomial i f =>
    rw [sample_monomial,Polynomial.map_monomial,
      show pull 0 f = PowerSeries.C (evalRingHom 0 f) by
        change eval₂ PowerSeries.C 0 f = PowerSeries.C (f.eval 0)
        simpa using (eval₂_at_apply (p := f) PowerSeries.C 0)]
    exact (eval₂_monomial _ _).symm

theorem sample_branch (z : Ser) (x : RTree) :
    sample z (branch x) = z + sample z (S x) := by rw [branch,map_add,sample_C,pull_X]

theorem sample_zero_S (x : RTree) :
    sample 0 (S x) = PowerSeries.X ^ x.order := by
  have h := sample_zero (branch x)
  rwa [sample_branch,zero_add,branch_mod,map_pow,pull_X] at h

def rootStep (x : RTree) (z : Ser) : Ser := -sample z (S x)

theorem rootStep_contract (x : RTree) {z w : Ser} {n : ℕ}
    (hn : (n : ℕ∞) ≤ (z-w).order) :
    ((n+1 : ℕ) : ℕ∞) ≤ (rootStep x z - rootStep x w).order := by
  obtain ⟨g,hg⟩ := sample_diff z w (branchProduct x.children)
  have he : rootStep x z - rootStep x w = -(PowerSeries.X * ((z-w)*g)) := by
    rw [rootStep,rootStep,S_eq,map_mul,map_mul,sample_X,sample_X,← hg]
    ring
  rw [he,PowerSeries.order_neg,PowerSeries.order_mul,PowerSeries.order_X,
    PowerSeries.order_mul,Nat.cast_succ,add_comm (n:ℕ∞)]
  exact add_le_add le_rfl (hn.trans le_self_add)

def approx (x : RTree) : ℕ → Ser
  | 0 => 0
  | n+1 => rootStep x (approx x n)

theorem approx_agree (x : RTree) {n m : ℕ} (h : n ≤ m) :
    (n : ℕ∞) ≤ (approx x n - approx x m).order := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact rootStep_contract x (ih (Nat.le_of_succ_le_succ h))

/-- The formal branch root in ℚ[[y]]. -/
def zeta (x : RTree) : Ser :=
  PowerSeries.mk fun i => PowerSeries.coeff i (approx x (i+1))

theorem approx_zeta (x : RTree) (n : ℕ) :
    (n : ℕ∞) ≤ (approx x n - zeta x).order := by
  apply PowerSeries.nat_le_order
  intro i hi
  rw [map_sub,sub_eq_zero,zeta,PowerSeries.coeff_mk]
  have h := PowerSeries.nat_le_order_iff.mp (approx_agree x (show i+1 ≤ n from hi)) i
    (Nat.lt_succ_self _)
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

theorem zeta_fixed (x : RTree) : zeta x = rootStep x (zeta x) := by
  apply PowerSeries.ext
  intro i
  have h := PowerSeries.nat_le_order_iff.mp (rootStep_contract x (approx_zeta x i)) i
    (Nat.lt_succ_self _)
  rw [map_sub,sub_eq_zero] at h
  conv_lhs => rw [zeta,PowerSeries.coeff_mk,approx]
  exact h

theorem zeta_root (x : RTree) : sample (zeta x) (branch x) = 0 := by
  rw [sample_branch,← eq_neg_iff_add_eq_zero]
  exact zeta_fixed x

theorem zeta_unique (x : RTree) {z : Ser} (h : sample z (branch x) = 0) :
    z = zeta x := by
  rw [sample_branch,← eq_neg_iff_add_eq_zero] at h
  have hfix : z = rootStep x z := h
  have ho (n : ℕ) : (n : ℕ∞) ≤ (z-zeta x).order := by
    induction n with
    | zero => simp
    | succ n ih =>
      simpa only [← hfix,← zeta_fixed] using rootStep_contract x ih
  apply PowerSeries.ext
  intro i
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    exact PowerSeries.nat_le_order_iff.mp (ho (i+1)) i (Nat.lt_succ_self _))

end StanleyM3.Connected

