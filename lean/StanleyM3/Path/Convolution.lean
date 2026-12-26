module
public import StanleyM3.Path.Division

/-! The kernel of the marked-coefficient convolution. The support and
upper-type data through L determine one common kernel through L. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree Finset Polynomial
open scoped Classical

variable {x y : RTree} {j d l L : ℕ}

def summand (x : RTree) (l d : ℕ) : R :=
  if Present x d then (upper x d).Q * invLayer (product x d) (l-d) else 0

def K (x : RTree) (l : ℕ) : R :=
  (if l = 0 then 1 else 0) + ∑ d ∈ Icc 1 l, summand x l d

@[simp] theorem K_zero (x : RTree) : K x 0 = 1 := by simp [K]

theorem K_pos (x : RTree) (hl : 0 < l) :
    K x l = ∑ d ∈ Icc 1 l, summand x l d := by rw [K, ite_eq_right hl.ne', zero_add]

theorem SameThrough.K_eq (h : SameThrough x y L) (hl : l ≤ L) (hb : 2*l ≤ x.order) :
    K x l = K y l := by
  rw [K, K]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hp, hh⟩ := mem_Icc.mp hd
  have hd' := hh.trans hl
  by_cases hx : Present x d
  · rw [summand, summand, ite_eq_left hx, ite_eq_left ((h.present d hd').mp hx),
      h.upper d hd' hp hx, h.product_eq hd' (by omega)]
  rw [summand, summand, ite_eq_right hx, ite_eq_right (mt (h.present d hd').mpr hx)]

theorem K_bound (x : RTree) (l : ℕ) : (wt (K x l)).natDegree ≤ l := by
  by_cases h : l = 0
  · simp [h]
  rw [K_pos x (Nat.pos_of_ne_zero h), map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  obtain ⟨hp, hh⟩ := mem_Icc.mp hd
  rw [summand]
  split
  · next hx =>
    rw [map_mul]
    refine natDegree_mul_le.trans ?_
    have hq := (bounds (upper x d)).1.trans_eq (hx.upper_order hp)
    have hi : (wt (invLayer (product x d) (l-d))).natDegree ≤ l-d := by
      rw [invLayer_pure]
      exact natDegree_C_mul_X_pow_le ..
    omega
  simp

theorem K_constant (x : RTree) (l : ℕ) : layer (K x l) 0 = if Present x l then 1 else 0 := by
  by_cases h : l = 0
  · simp [h, layer, present_zero]
  have hp := Nat.pos_of_ne_zero h
  rw [K_pos x hp, layer, map_sum, finsetSum_coeff, sum_eq_single_of_mem l
    (mem_Icc.mpr ⟨hp, le_rfl⟩)]
  · rw [summand]
    split
    · next hl =>
      rw [Nat.sub_self, invLayer_zero, mul_one]
      exact (bounds _).2
    · simp
  intro d hd hne
  have hdl := (mem_Icc.mp hd).2
  change layer (summand x l d) 0 = 0
  rw [summand]
  split
  · rw [layer_product_pure _ (invLayer_pure ..), ite_eq_right (by omega)]
  simp [layer]

theorem term_expand (x : RTree) (j d : ℕ) :
    term x j d = ∑ h ∈ range (j-d+1), summand x (j-h) d * layer x.P h := by
  by_cases hp : Present x d
  · rw [term, ite_eq_left hp, quotient, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [summand, ite_eq_left hp, mul_assoc, show j-d-h = j-h-d by omega]
  simp [term, summand, hp]

theorem triangle (f : ℕ → ℕ → R) (j : ℕ) :
    ∑ d ∈ Icc 1 j, ∑ h ∈ range (j-d+1), f d h =
      ∑ h ∈ range (j+1), ∑ d ∈ Icc 1 (j-h), f d h := by
  calc
    _ = ∑ d ∈ Icc 1 j, ∑ h ∈ range (j+1), if d+h ≤ j then f d h else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have hh := (mem_Icc.mp hd).2
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext h
      rw [mem_filter, mem_range, mem_range]
      omega
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun h hh => ?_
      have hh' := mem_range.mp hh
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      rw [mem_filter, mem_Icc, mem_Icc]
      omega

/-- Equation (markpath) in convolution form. -/
theorem convolution (x : RTree) (hj : 2*j < x.order) :
    E x j = ∑ h ∈ range (j+1), K x (j-h) * layer x.P h := by
  rw [markpath x hj]
  simp only [term_expand]
  rw [triangle (fun d h => summand x (j-h) d * layer x.P h) j]
  simp only [K, add_mul, sum_add_distrib, sum_mul]
  congr 1
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)), Nat.sub_self, ite_eq_left rfl, one_mul]
  intro h hh hn
  have := mem_range.mp hh
  rw [ite_eq_right (by omega), zero_mul]

end StanleyM3.Path
