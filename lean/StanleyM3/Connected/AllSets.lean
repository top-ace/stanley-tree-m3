module
public import StanleyM3.Connected.Bounds

/-! The full connected-set identity (sets). Its polynomial for a branch
avoiding the centroid is obtained by giving root-containing sets one
additional boundary edge. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree
open MvPolynomial (pderiv)

/-- Mark one component of the full cut polynomial and keep its size. -/
def allSets (x : RTree) : ℚ[X][X] :=
  ∑ i ∈ Finset.range x.order, C (geo (pderiv (i+1) x.U)) * X^(i+1)

/-- Contributions of connected sets entirely in a single branch. -/
def avoiding (s : Multiset RTree) : ℚ[X][X] :=
  (s.map fun y => allSets y + C (X-1) * S y).sum

theorem allSets_zero (x : RTree) : (allSets x).coeff 0 = 0 := by
  simp [allSets]

theorem allSets_coeff (x : RTree) (i : ℕ) :
    (allSets x).coeff (i+1) = geo (pderiv (i+1) x.U) := by
  rw [allSets,finsetSum_coeff]
  by_cases hi : i < x.order
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
    intro j _ hne
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]
  rw [pderiv_U,ite_eq_right (by omega),map_zero]
  apply Finset.sum_eq_zero
  intro j hj
  have := Finset.mem_range.mp hj
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem allSets_congr {x y : RTree} (hu : x.U = y.U) : allSets x = allSets y := by
  ext i : 2
  cases i with
  | zero => rw [allSets_zero,allSets_zero]
  | succ j => rw [allSets_coeff,allSets_coeff,hu]

theorem avoiding_zero (s : Multiset RTree) : (avoiding s).coeff 0 = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [avoiding]
  | @cons x s ih =>
    rw [show avoiding (x ::ₘ s) = allSets x + C (X-1) * S x + avoiding s by simp [avoiding],
      coeff_add,coeff_add,allSets_zero,coeff_C_mul,S_zero,ih,mul_zero,zero_add,zero_add]

theorem avoiding_coeff (s : Multiset RTree) (i : ℕ) :
    (avoiding s).coeff (i+1) = X * marks (i+1) s := by
  induction s using Multiset.induction_on with
  | empty => simp [avoiding,marks]
  | @cons x s ih =>
    rw [show avoiding (x ::ₘ s) = allSets x + C (X-1) * S x + avoiding s by simp [avoiding],
      coeff_add,coeff_add,allSets_coeff,coeff_C_mul,ih,← contribution,
      show marks (i+1) (x ::ₘ s) = mark (i+1) x.D + marks (i+1) s by simp [marks],mul_add]

/-- Sets meeting the root, and the disjoint alternatives avoiding it. -/
theorem allSets_eq (x : RTree) : allSets x = S x + avoiding x.children := by
  ext i : 2
  cases i with
  | zero => rw [coeff_add,allSets_zero,S_zero,avoiding_zero,zero_add]
  | succ j => rw [coeff_add,allSets_coeff,avoiding_coeff,geo_derivative]

end StanleyM3.Connected

