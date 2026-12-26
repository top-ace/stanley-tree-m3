module
public import StanleyM3.Polynomials
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! A partial derivative lowers weight by the index of the marked variable.
The top layer of an attachment factor records precisely its completion. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree
open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self)

theorem layer_add (F G : R) (i : ℕ) : layer (F+G) i = layer F i + layer G i := by
  simp [layer]

theorem pderiv_layer (F : R) (i v : ℕ) :
    pderiv v (layer F i) = if v ≤ i then layer (pderiv v F) (i-v) else 0 := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C a =>
    cases i <;> simp [layer,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    rw [layer_add,map_add (pderiv v),hf,hg,map_add (pderiv v),layer_add]
    split <;> simp
  | mul_X F k hf =>
    change pderiv v (layer (F * p k) i) = _
    rw [layer_mul_p,pderiv_mul]
    by_cases hk : k = v
    · subst k
      rw [pderiv_X_self,mul_one,layer_add,layer_mul_p]
      by_cases hi : v ≤ i
      · rw [ite_eq_left hi,ite_eq_left hi,pderiv_mul,hf,p,pderiv_X_self,mul_one]
        split <;> simp
      rw [ite_eq_right hi,ite_eq_right hi,map_zero]
    rw [pderiv_X_of_ne hk,mul_zero,add_zero,layer_mul_p]
    by_cases hki : k ≤ i
    · rw [ite_eq_left hki,pderiv_mul,p,pderiv_X_of_ne hk,mul_zero,add_zero,hf]
      split_ifs <;> first | omega | simp [show i-k-v = i-v-k by omega]
    rw [ite_eq_right hki,map_zero,ite_eq_right (show ¬ k ≤ i-v by omega)]
    simp

theorem layer_Q_top (x : RTree) : layer x.Q x.order = x.U := by
  rw [layer,wt_Q,coeff_add,coeff_eq_zero_of_natDegree_lt x.P_degree,
    coeff_C_mul_X_pow,ite_eq_left rfl,zero_add]

theorem pderiv_U (x : RTree) (v : ℕ) :
    pderiv v x.U = if v ≤ x.order then layer (pderiv v x.Q) (x.order-v) else 0 := by
  rw [← layer_Q_top,pderiv_layer]

theorem pderiv_of_degree {F : R} {v : ℕ} (hv : (wt F).natDegree < v) :
    pderiv v F = 0 := by
  conv_lhs => rw [expand hv,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [pderiv_layer,ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi))]

theorem pderiv_forest {s : Multiset RTree} {v : ℕ} (h : ∀ x ∈ s, x.order < v) :
    pderiv v (forest s) = 0 := by
  induction s using Multiset.induction_on with
  | empty => rw [forest_zero,MvPolynomial.pderiv_one]
  | @cons x s ih =>
    rw [forest_cons,pderiv_mul,pderiv_of_degree ((bounds x).1.trans_lt
      (h x (Multiset.mem_cons_self ..))),ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)),
      zero_mul,mul_zero,add_zero]

theorem pderiv_P {x : RTree} {v : ℕ} (h : ∀ y ∈ x.children, y.order < v) :
    pderiv v x.P = 0 := pderiv_forest h

/-- The mark can be supplied by completion itself or by the omitted part.
The latter terms start at weight v before differentiation. -/
theorem pderiv_complete (F : R) {v a : ℕ} (hv : 0 < v) (ha : v ≤ a) :
    pderiv v (complete a F) = layer F (a-v) + complete (a-v) (pderiv v F) := by
  rw [complete,map_sum]
  simp only [pderiv_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single_of_mem (a-v) (Finset.mem_range.mpr (by omega))]
    · rw [Nat.sub_sub_self ha,p,pderiv_X_self,one_mul]
    · intro i hi hne
      have := Finset.mem_range.mp hi
      rw [p,pderiv_X_of_ne (by omega),zero_mul]
  · rw [← Finset.sum_range_add_sum_Ico _ ha,Finset.sum_Ico_eq_sum_range,complete]
    have hz : (∑ i ∈ Finset.range v, p (a-i) * pderiv v (layer F i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [pderiv_layer,ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi)),mul_zero]
    rw [hz,zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [pderiv_layer,ite_eq_left (by omega),show v+i-v = i by omega,
      show a-(v+i) = a-v-i by omega]

/-- Equation (deriv) in §2, also valid at j = 0. -/
theorem pderiv_Q (x : RTree) {j : ℕ} (hj : j < x.order) :
    pderiv (x.order-j) x.Q = layer x.P j + pderiv (x.order-j) x.P +
      complete j (pderiv (x.order-j) x.P) := by
  rw [Q_eq,map_add (pderiv _),U,pderiv_complete _ (by omega) (by omega),
    Nat.sub_sub_self hj.le]
  ring

theorem pderiv_Q_short {x : RTree} {j : ℕ} (hj : j < x.order)
    (h : ∀ y ∈ x.children, y.order < x.order-j) :
    pderiv (x.order-j) x.Q = layer x.P j := by
  rw [pderiv_Q x hj,pderiv_P h]
  simp [complete,layer]

theorem pderiv_Q_below (x : RTree) {i j : ℕ} (hi : i < j) (hj : j < x.order) :
    layer (pderiv (x.order-j) x.Q) i = layer (pderiv (x.order-j) x.P) i := by
  rw [pderiv_Q x hj,layer_add,layer_add]
  have low {F : R} (h : Pure j F) : layer F i = 0 := by
    rw [layer,h,coeff_C_mul_X_pow,ite_eq_right hi.ne]
  rw [low (layer_pure _ _),low (complete_pure _ _),zero_add,add_zero]

end StanleyM3.Connected

