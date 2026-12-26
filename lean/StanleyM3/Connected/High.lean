module
public import StanleyM3.Connected.Layers

/-! Differentiating the weight-a layer directly gives the high-variable
identity used in the connected-set bound. At all smaller weights each
factor has zero derivative, so only the two endpoints of the convolution
contribute. This avoids passing to a formal logarithm. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree
open MvPolynomial (pderiv pderiv_mul)
variable {i v a : ℕ} {F G : R} {s t l h : Multiset RTree}

theorem pderiv_layer_mul (hF0 : layer F 0 = 1) (hG0 : layer G 0 = 1)
    (hF : ∀ j < i, pderiv v (layer F j) = 0)
    (hG : ∀ j < i, pderiv v (layer G j) = 0) :
    pderiv v (layer (F*G) i) = pderiv v (layer F i) + pderiv v (layer G i) := by
  have h : layer (F*G) i =
      ∑ b ∈ Finset.antidiagonal i, layer F b.1 * layer G b.2 := by
    rw [layer,map_mul,coeff_mul]
    rfl
  rw [h,map_sum]
  simp only [pderiv_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single_of_mem (i,0) (by simp),hG0,mul_one]
    rintro ⟨j,k⟩ hj hne
    simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hj hne
    rw [hF j (by omega),zero_mul]
  · rw [Finset.sum_eq_single_of_mem (0,i) (by simp),hF0,one_mul]
    rintro ⟨j,k⟩ hj hne
    simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hj hne
    rw [hG k (by omega),mul_zero]

theorem pderiv_layer_Q {x : RTree} (ho : x.order = a)
    (hc : ∀ y ∈ x.children, y.order < v) (i : ℕ) :
    pderiv v (layer x.Q i) = if i = a then pderiv v x.U else 0 := by
  have h : layer x.U i = if i = a then x.U else 0 := by
    rw [layer,U_pure,coeff_C_mul_X_pow,ho]
  rw [Q_eq,layer_add,map_add (pderiv v),pderiv_layer,pderiv_P hc,h]
  split_ifs <;> simp [layer]

theorem high_product (ha : ∀ x ∈ s, x.order = a)
    (hc : ∀ x ∈ s, ∀ y ∈ x.children, y.order < v)
    (hl : ∀ x ∈ l, x.order < v) (hi : i ≤ a) :
    pderiv v (layer (forest (s+l)) i) =
      if i = a then pderiv v (s.map U).sum else 0 := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rw [zero_add,pderiv_layer,pderiv_forest hl]
    simp [layer]
  | @cons x s ih =>
    have hm := Multiset.mem_cons_self x s
    have hx := pderiv_layer_Q (ha x hm) (hc x hm)
    have hs := fun {j} (hj : j ≤ a) => ih (fun y hy => ha y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hc y (Multiset.mem_cons_of_mem hy)) hj
    rw [Multiset.cons_add,forest_cons,pderiv_layer_mul (bounds x).2 (forest_bound _).2
      (fun j hj => by rw [hx,ite_eq_right (by omega)])
      (fun j hj => by rw [hs (hj.le.trans hi),ite_eq_right (by omega)]),
      hx,hs hi,Multiset.map_cons,Multiset.sum_cons,map_add (pderiv v)]
    split <;> simp

/-- Only equality in weight a is required from the centroid window. -/
theorem high_sum_U (ha : ∀ x ∈ s+t, x.order = a)
    (hc : ∀ x ∈ s+t, ∀ y ∈ x.children, y.order < v)
    (hl : ∀ x ∈ l+h, x.order < v)
    (hw : layer (node (s+l)).P a = layer (node (t+h)).P a) :
    pderiv v (s.map U).sum = pderiv v (t.map U).sum := by
  have e := congrArg (pderiv v) hw
  rw [P_node,P_node,high_product (s := s) (l := l)
      (fun x hx => ha x (Multiset.mem_add.mpr (.inl hx)))
      (fun x hx => hc x (Multiset.mem_add.mpr (.inl hx)))
      (fun x hx => hl x (Multiset.mem_add.mpr (.inl hx))) le_rfl,
    high_product (s := t) (l := h)
      (fun x hx => ha x (Multiset.mem_add.mpr (.inr hx)))
      (fun x hx => hc x (Multiset.mem_add.mpr (.inr hx)))
      (fun x hx => hl x (Multiset.mem_add.mpr (.inr hx))) le_rfl,
    ite_eq_left rfl,ite_eq_left rfl] at e
  exact e

end StanleyM3.Connected

