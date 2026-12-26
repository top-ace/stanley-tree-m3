module
public import StanleyM3.Connected.Marked
public import StanleyM3.Connected.Reconstruction

/-! The connected-set test of §2. Equality of the sums of the omitted
polynomials determines both sums needed to remove the large branches. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree
variable {a : ℕ} {s t l h : Multiset RTree}

theorem complete_add (n : ℕ) (F G : R) :
    complete n (F+G) = complete n F + complete n G := by
  simp only [complete,layer,map_add wt,coeff_add,mul_add,Finset.sum_add_distrib]

theorem sum_U (ha : ∀ x ∈ s, x.order = a) :
    (s.map U).sum = complete a (s.map P).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [complete,layer]
  | @cons x s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,
      complete_add,ih (fun y hy => ha y (Multiset.mem_cons_of_mem hy)),U,
      ha x (Multiset.mem_cons_self ..)]

theorem sum_S_coeff (ha : ∀ x ∈ s, x.order = a) (j : ℕ) :
    (s.map fun x => (S x).coeff j).sum = if j ≤ a then geo (layer (s.map P).sum (a-j)) else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [layer]
  | @cons x s ih =>
    have hx := ha x (Multiset.mem_cons_self ..)
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,
      ih (fun y hy => ha y (Multiset.mem_cons_of_mem hy)),
      show layer (x.P + (s.map P).sum) (a-j) =
        layer x.P (a-j) + layer (s.map P).sum (a-j) by simp [layer],map_add geo]
    by_cases hj : j ≤ a
    · rw [S_coeff x (hj.trans_eq hx.symm),hx,ite_eq_left hj,ite_eq_left hj]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [S_degree]; omega),ite_eq_right hj,ite_eq_right hj,zero_add]

theorem marks_eq_of_sum_P (ha : ∀ x ∈ s+t, x.order = a)
    (hP : (s.map P).sum = (t.map P).sum) (j : ℕ) :
    marks (j+1) s = marks (j+1) t := by
  have hs : ∀ x ∈ s, x.order = a := fun x hx => ha x (Multiset.mem_add.mpr (.inl hx))
  have ht : ∀ x ∈ t, x.order = a := fun x hx => ha x (Multiset.mem_add.mpr (.inr hx))
  apply mul_left_cancel₀ (X_ne_zero : (X:ℚ[X]) ≠ 0)
  rw [marks_mul,marks_mul,sum_U hs,sum_U ht,sum_S_coeff hs,sum_S_coeff ht,hP]

theorem S_coeff_eq_of_marks (hU : (node s).U = (node t).U) {j : ℕ}
    (hm : marks (j+1) s = marks (j+1) t) :
    (S (node s)).coeff (j+1) = (S (node t)).coeff (j+1) := by
  have he := congrArg (fun f : R => geo (MvPolynomial.pderiv (j+1) f)) hU
  rw [geo_derivative,geo_derivative,children_node,children_node,hm] at he
  exact add_right_cancel he

/-- Equal U and equal sums of P recover all branches of the prescribed
order, after removing an arbitrary common forest. -/
theorem test (ha : ∀ x ∈ s+t, x.order = a)
    (hU : (node (s+l)).U = (node (t+l)).U)
    (hP : (s.map P).sum = (t.map P).sum) : s = t := by
  have he : S (node (s+l)) = S (node (t+l)) := by
    ext i : 2
    cases i with
    | zero => rw [S_zero,S_zero]
    | succ j =>
      apply S_coeff_eq_of_marks hU
      rw [marks_add,marks_add,marks_eq_of_sum_P ha hP]
  have hc := congrArg children (S_injective he)
  rw [children_node,children_node] at hc
  exact add_right_cancel hc

theorem sum_P_ne (ha : ∀ x ∈ s+t, x.order = a)
    (hU : (node (s+l)).U = (node (t+h)).U) (hH : forest l = forest h)
    (hne : node (s+l) ≠ node (t+h)) : (s.map P).sum ≠ (t.map P).sum := by
  have e := forest_injective hH
  subst h
  intro hP
  exact hne (congrArg (fun u => node (u+l)) (test ha hU hP))

end StanleyM3.Connected

