module
public import StanleyM3.HFT.Reflection
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

/-- Completion with an explicit cutoff. -/
def L (r : ℕ) (p : ℕ → E) (F : E[X]) :=
  (∑ i ∈ Finset.Ico 1 (r+1), p i * F.coeff i) - F.coeff 0

variable {p' : ℕ → E}
theorem L_add (F G : E[X]) : L r p' (F+G) = L r p' F + L r p' G := by
  simp only [L,coeff_add,mul_add,Finset.sum_add_distrib]; ring
theorem L_sub (F G : E[X]) : L r p' (F-G) = L r p' F - L r p' G := by
  simp only [L,coeff_sub,mul_sub,Finset.sum_sub_distrib]; ring
theorem L_mul (c : E) (F : E[X]) : L r p' (C c*F) = c * L r p' F := by
  simp only [L,coeff_C_mul,mul_sub,Finset.mul_sum,mul_left_comm c]
theorem L_C (c : E) : L r p' (C c) = -c := by
  unfold L
  rw [Finset.sum_eq_zero,coeff_C_zero,zero_sub]
  intro i hi
  have := Finset.mem_Ico.mp hi
  rw [coeff_C,ite_eq_right (by omega),mul_zero]
theorem L_one : L r p' (1 : E[X]) = -1 := by simpa using (L_C (p' := p') (r := r) 1)
theorem L_tree (π : R →+* E) {x : RTree} (hx : x.order ≤ r) :
    L r (π ∘ p) (x.D.map π) = 0 := by
  unfold L
  rw [coeff_map,D_eq,coeff_add,core_zero,coeff_C_zero,zero_add,completion_sum x hx,map_sum π,sub_eq_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_Ico.mp hi
  rw [coeff_map,coeff_add,coeff_C,ite_eq_right (by omega),add_zero,map_mul]
  rfl

theorem L_cut (hp : P.natDegree ≤ r) : L r p' P = L P.natDegree p' P := by
  induction r,hp using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [← ih,L,L,Finset.sum_Ico_succ_top (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m+1),mul_zero,add_zero]

variable [CharZero E] {π : R →+* E}

theorem lower_mono (π : R →+* E) (hi : n ≤ i) : lower π n ≤ lower π i :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono (Set.Icc_subset_Icc_right hi))

theorem lower_p (π : R →+* E) (hi : 1 ≤ i) (hn : i ≤ n) : π (p i) ∈ lower π n :=
  IntermediateField.subset_adjoin _ _ ⟨i,⟨hi,hn⟩,rfl⟩

theorem L_degree (hi : Independent π r) (hp : P.natDegree < r)
    (hc : ∀ i, P.coeff i ∈ lower π n) (h : L r (π ∘ p) P = 0) : P.natDegree ≤ n := by
  by_contra! hn
  let k := P.natDegree
  have hk : 1 ≤ k := by unfold k; omega
  have ht := independent_variable hi hk hp
  let H := lower π (k-1)
  have hl (i : ℕ) : P.coeff i ∈ H := lower_mono π (by unfold k; omega : n ≤ k-1) (hc i)
  have hs : (∑ i ∈ Finset.Ico 1 k, (π ∘ p) i * P.coeff i) ∈ H := by
    apply sum_mem
    intro i hi
    have e := Finset.mem_Ico.mp hi
    exact mul_mem (lower_p π e.1 (by omega : i ≤ k-1)) (hl _)
  have hz : P.coeff k ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hk)
  rw [L_cut hp.le,L,Finset.sum_Ico_succ_top hk,sub_eq_zero] at h
  have hem : π (p k) ∈ H := by
    have e : π (p k) = (P.coeff 0 - ∑ i ∈ Finset.Ico 1 k, (π ∘ p) i * P.coeff i) / P.coeff k := by
      rw [eq_div_iff hz,eq_sub_iff_add_eq',← h]; rfl
    rw [e]
    exact div_mem (sub_mem (hl _) hs) (hl _)
  exact ht (isAlgebraic_algebraMap (A := E) (⟨_,hem⟩ : H))
end StanleyM3.HFT.Eliminate
