module
public import StanleyM3.Path.Truncation
public import StanleyM3.Connected.Layers

/-! A marked large component has a unique highest vertex. The derivative
of the omitted polynomial records the upper tree with its root omitted.
Completion then restores precisely the root factor of the upper tree. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree Finset Polynomial
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical

variable {x y z w : RTree} {i j k d b : ℕ}

/-- The coefficient of the mark of size a-j in a branch of order a. -/
def E (x : RTree) (j : ℕ) : R := pderiv (x.order-j) x.Q

def piece (f : RTree → R) (x : RTree) (j d : ℕ) : R :=
  if Present x d then f (upper x d) * layer (lower x d).P (j-d) else 0

def column (f : RTree → R) (x : RTree) (j : ℕ) : R :=
  ∑ d ∈ Icc 1 j, piece f x j d

theorem trim_sum (f : ℕ → R) (hp : 0 < b) (hb : b ≤ j)
    (hz : ∀ d, 0 < d → d < b → f d = 0) :
    ∑ d ∈ Icc 1 j, f d = f b + ∑ i ∈ Icc 1 (j-b), f (b+i) := by
  have hs : Icc b j ⊆ Icc 1 j :=
    fun _ h => mem_Icc.mpr ⟨hp.trans_le (mem_Icc.mp h).1, (mem_Icc.mp h).2⟩
  have he : ∑ d ∈ Icc b j, f d = ∑ d ∈ Icc 1 j, f d := by
    apply sum_subset hs
    intro d hd h
    obtain ⟨hp', hj⟩ := mem_Icc.mp hd
    exact hz d hp' (lt_of_not_ge (fun h' => h (mem_Icc.mpr ⟨h', hj⟩)))
  rw [← he, ← add_sum_erase _ f (mem_Icc.mpr ⟨le_rfl, hb⟩)]
  congr 1
  symm
  refine sum_bij (fun i _ => b+i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · intro i _ k _ he
    exact Nat.add_left_cancel he
  intro d hd
  obtain ⟨hne, h⟩ := mem_erase.mp hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  exact ⟨d-b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

theorem piece_shift (hw : w.order ≤ j) (hb : 2*j ≤ (link w y).order)
    (hp : 0 < i) (hi : i ≤ j-w.order) :
    piece P (link w y) j (w.order+i) = w.P * piece Q y (j-w.order) i := by
  have h : 2*(w.order+i) ≤ (link w y).order := by omega
  unfold piece
  by_cases he : Present y i
  · rw [ite_eq_left (lift_position w he), ite_eq_left he, upper_shift h hp he, P_link,
      (shift_identify h he).2, mul_assoc, Nat.sub_sub]
  rw [ite_eq_right (mt (shift_present h).mp he), ite_eq_right he, mul_zero]

theorem step_column (hw : w.order ≤ j) (hb : 2*j ≤ (link w y).order) :
    column P (link w y) j = w.P * (layer y.P (j-w.order) + column Q y (j-w.order)) := by
  have hwy : w.order ≤ y.order := by rw [order_link] at hb; omega
  rw [column, trim_sum _ w.order_pos hw, mul_add, column, mul_sum]
  · congr 1
    · rw [piece, ite_eq_left (at_link ..), upper_first hwy, (link_identify hwy).2]
    exact sum_congr rfl fun _ hi => piece_shift hw hb (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  intro d hp hd
  have hn : ¬Present (link w y) d := fun h =>
    hd.not_ge (descend_position h hp (by omega) hwy).1
  rw [piece, ite_eq_right hn]

theorem layer_product_pure (f : R) {g : R} (hg : Pure i g) (k : ℕ) :
    layer (f*g) k = if i ≤ k then layer f (k-i) * g else 0 := by
  unfold Pure at hg
  simp only [layer, map_mul, hg, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C]

theorem complete_product (f : R) {g : R} (hg : Pure i g) (h : i ≤ j) :
    complete j (f*g) = complete (j-i) f * g := by
  rw [complete, ← sum_range_add_sum_Ico _ h, sum_Ico_eq_sum_range]
  have hz : ∑ k ∈ range i, p (j-k) * layer (f*g) k = 0 := by
    exact sum_eq_zero fun k hk => by
      rw [layer_product_pure _ hg, ite_eq_right (not_le_of_gt (mem_range.mp hk)), mul_zero]
  rw [hz, zero_add, complete, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [layer_product_pure _ hg, ite_eq_left (by omega), Nat.add_sub_cancel_left,
    Nat.sub_sub, mul_assoc]

theorem complete_sum {α : Type} (s : Finset α) (j : ℕ) (f : α → R) :
    complete j (∑ i ∈ s, f i) = ∑ i ∈ s, complete j (f i) := by
  simp only [complete, layer, map_sum, finsetSum_coeff, mul_sum]
  rw [sum_comm]

theorem restore_piece (hd : 0 < d) (hdj : d ≤ j) :
    piece P x j d + complete j (piece P x j d) = piece Q x j d := by
  unfold piece
  by_cases h : Present x d
  · rw [ite_eq_left h, ite_eq_left h, complete_product _ (layer_pure ..) (Nat.sub_le _ _),
      Nat.sub_sub_self hdj, Q_eq, U, h.upper_order hd, add_mul]
  simp [h, complete, layer]

theorem restore_column (x : RTree) (j : ℕ) :
    column P x j + complete j (column P x j) = column Q x j := by
  rw [column, complete_sum, ← sum_add_distrib, column]
  exact sum_congr rfl fun _ h => restore_piece (mem_Icc.mp h).1 (mem_Icc.mp h).2

theorem restore_mark (hj : j < x.order)
    (h : pderiv (x.order-j) x.P = column P x j) :
    E x j = layer x.P j + column Q x j := by
  rw [E, Connected.pderiv_Q x hj, h, add_assoc, restore_column]

theorem empty_column (f : RTree → R) (h : ∀ y ∈ x.children, y.order < x.order-j) :
    column f x j = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hp, hl⟩ := mem_Icc.mp hd
  have hn : ¬Present x d := by
    intro h'
    obtain ⟨y, hy, he⟩ := exists_large_child h' hp
    have := h y hy
    omega
  rw [piece, ite_eq_right hn]

/-- Equation (highest). No separate choice of an embedding or of an
enumeration of sibling subtrees enters the formula. -/
theorem highest (x : RTree) (hj : 2*j < x.order) :
    pderiv (x.order-j) x.P = column P x j := by
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    by_cases h : ∀ y ∈ x.children, y.order < x.order-j
    · rw [Connected.pderiv_P h, empty_column _ h]
    push Not at h
    obtain ⟨y, hy, ht⟩ := h
    obtain ⟨w, rfl⟩ := link_of_child hy
    rw [order_link] at hj ht
    have hp := w.order_pos
    have hw : w.order ≤ j := by omega
    have hsmall := ih (j-w.order) (by omega) y (by omega)
    have hE := restore_mark (by omega) hsmall
    have hlow : pderiv ((link w y).order-j) w.P = 0 :=
      Connected.pderiv_of_degree (w.P_degree.trans (by rw [order_link]; omega))
    rw [P_link, pderiv_mul, hlow, zero_mul, zero_add, step_column hw (by rw [order_link]; omega),
      ← hE, E, order_link, show w.order + y.order - j = y.order - (j-w.order) by omega]

theorem marked_lower (x : RTree) (hj : 2*j < x.order) :
    E x j = layer x.P j + ∑ d ∈ Icc 1 j, piece Q x j d :=
  restore_mark (by omega) (highest x hj)

@[simp] theorem E_zero (x : RTree) : E x 0 = 1 := by
  rw [marked_lower x (by simpa using x.order_pos), P_zero]
  simp

end StanleyM3.Path
