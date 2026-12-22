module
public import StanleyM3.HFT.SmallTrees

/-! Explicit identities for the eight unordered trees in the small-index table. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Small
open RTree Polynomial
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2000000

theorem U_of_L (x : RTree) :
    x.U = ∑ i ∈ Finset.range x.order, p (x.order-i) * x.L.coeff (x.order-i) := by
  unfold U complete
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [L,coeff_reflect,revAt_le (Nat.sub_le _ _),Nat.sub_sub_self h.le]
  rfl

def z (n i : ℕ) (h : i < n) : Low n := MvPolynomial.X ⟨i,h⟩

theorem inc_z (n i : ℕ) (h : i < n) : inc n (z n i h) = p (i+1) := inc_var _

theorem sample_z (n i : ℕ) (h : i < n) :
    sample n (z n i h) = if i = 0 then 2 else if i = 1 then 5 else 11 := sample_var _

theorem L1 : t1.L = C (1) * X ^ 1 := by
  rw [L_eq,t1,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

theorem U1 : t1.U = p 1 := by
  rw [U_of_L, order1, L1]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

theorem D1 : t1.D = C (p 1) + C (1) * X ^ 1 := by
  rw [D_eq,L1,U1,add_comm] <;> ring

theorem L2 : t2.L = C (p 1) * X ^ 1 + C (1) * X ^ 2 := by
  rw [L_eq,t2,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D1,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

theorem U2 : t2.U = p 1 * p 1 + p 2 := by
  rw [U_of_L, order2, L2]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

theorem D2 : t2.D = C (p 1 * p 1 + p 2) + C (p 1) * X ^ 1 + C (1) * X ^ 2 := by
  rw [D_eq,L2,U2,add_comm] <;> ring

theorem L3 : t3.L = C (p 1 * p 1) * X ^ 1 + C (2 * p 1) * X ^ 2 + C (1) * X ^ 3 := by
  rw [L_eq,t3,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D1,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

theorem U3 : t3.U = p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3 := by
  rw [U_of_L, order3, L3]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

theorem D3 : t3.D = C (p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3) + C (p 1 * p 1) * X ^ 1 + C (2 * p 1) * X ^ 2 + C (1) * X ^ 3 := by
  rw [D_eq,L3,U3,add_comm] <;> ring

theorem L4 : t4.L = C (p 1 * p 1 + p 2) * X ^ 1 + C (p 1) * X ^ 2 + C (1) * X ^ 3 := by
  rw [L_eq,t4,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D2,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

theorem U4 : t4.U = p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3 := by
  rw [U_of_L, order4, L4]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

theorem D4 : t4.D = C (p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3) + C (p 1 * p 1 + p 2) * X ^ 1 + C (p 1) * X ^ 2 + C (1) * X ^ 3 := by
  rw [D_eq,L4,U4,add_comm] <;> ring

theorem L5 : t5.L = C (p 1 * p 1 * p 1) * X ^ 1 + C (3 * p 1 * p 1) * X ^ 2 + C (3 * p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [L_eq,t5,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D1,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

theorem U5 : t5.U = p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 3 * p 1 * p 3 + p 4 := by
  rw [U_of_L, order5, L5]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

theorem D5 : t5.D = C (p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 3 * p 1 * p 3 + p 4) + C (p 1 * p 1 * p 1) * X ^ 1 + C (3 * p 1 * p 1) * X ^ 2 + C (3 * p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [D_eq,L5,U5,add_comm] <;> ring

theorem L6 : t6.L = C (p 1 * p 1 * p 1 + p 1 * p 2) * X ^ 1 + C (2 * p 1 * p 1 + p 2) * X ^ 2 + C (2 * p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [L_eq,t6,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D1,D2,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

theorem U6 : t6.U = p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 2 * p 1 * p 3 + p 2 * p 2 + p 4 := by
  rw [U_of_L, order6, L6]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

theorem D6 : t6.D = C (p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 2 * p 1 * p 3 + p 2 * p 2 + p 4) + C (p 1 * p 1 * p 1 + p 1 * p 2) * X ^ 1 + C (2 * p 1 * p 1 + p 2) * X ^ 2 + C (2 * p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [D_eq,L6,U6,add_comm] <;> ring

theorem L7 : t7.L = C (p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3) * X ^ 1 + C (p 1 * p 1) * X ^ 2 + C (2 * p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [L_eq,t7,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D3,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

theorem U7 : t7.U = p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 3 * p 1 * p 3 + p 4 := by
  rw [U_of_L, order7, L7]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

theorem D7 : t7.D = C (p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 3 * p 1 * p 3 + p 4) + C (p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3) * X ^ 1 + C (p 1 * p 1) * X ^ 2 + C (2 * p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [D_eq,L7,U7,add_comm] <;> ring

theorem L8 : t8.L = C (p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3) * X ^ 1 + C (p 1 * p 1 + p 2) * X ^ 2 + C (p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [L_eq,t8,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D4,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

theorem U8 : t8.U = p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 2 * p 1 * p 3 + p 2 * p 2 + p 4 := by
  rw [U_of_L, order8, L8]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

theorem D8 : t8.D = C (p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 2 * p 1 * p 3 + p 2 * p 2 + p 4) + C (p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3) * X ^ 1 + C (p 1 * p 1 + p 2) * X ^ 2 + C (p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [D_eq,L8,U8,add_comm] <;> ring

end StanleyM3.HFT.Small
