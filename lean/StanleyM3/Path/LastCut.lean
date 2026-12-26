module
public import StanleyM3.Path.Division

/-! The last path cut recurrence. In a quotient of two nested off-path
products the denominator cancels as an actual list prefix. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree Finset
open scoped Classical

variable {x y w : RTree} {i j d b k : ℕ}

/-- The off-path factors between two positions, including the upper
endpoint of this interval and excluding the lower one. -/
def ratio (x : RTree) (i j : ℕ) : R :=
  off ((route x j).drop (route x i).length)

theorem product_ratio (hi : Present x i) (hj : Present x j)
    (h : i ≤ j) (hb : i+j ≤ x.order) :
    product x j = product x i * ratio x i j := by
  obtain ⟨r, he, _, _⟩ := nested_positions hi hj h hb
  simp [product, ratio, he, off_append]

theorem quotient_ratio (hi : Present x i) (hj : Present x j)
    (h : i ≤ j) (hb : i+j ≤ x.order) (k : ℕ) :
    quotient (product x j) (product x i) k = layer (ratio x i j) k := by
  rw [product_ratio hi hj h hb, quotient_mul _ (product_zero ..)]

def lastCut (f : RTree → R) (x : RTree) (j i : ℕ) : R :=
  if Present x i then f (upper x i) * complete (j-i) (ratio x i j) else 0

theorem lastCut_restore (hp : 0 < i) (hi : i ≤ j) :
    lastCut P x j i + complete j (lastCut P x j i) = lastCut Q x j i := by
  unfold lastCut
  split
  · next h =>
    rw [complete_product _ (complete_pure ..) (Nat.sub_le _ _), Nat.sub_sub_self hi,
      Q_eq, U, h.upper_order hp, add_mul]
  simp [complete, layer]

theorem lastCut_extend (h : Present y d) (hb : 2*(w.order+d) ≤ (link w y).order)
    (hp : 0 < i) (hi : i ≤ d) :
    lastCut P (link w y) (w.order+d) (w.order+i) = w.P * lastCut Q y d i := by
  have hb' : 2*(w.order+i) ≤ (link w y).order := by omega
  by_cases hi' : Present y i
  · have hr : ratio (link w y) (w.order+i) (w.order+d) = ratio y i d := by
      simp [ratio, (shift_identify hb h).1, (shift_identify hb' hi').1]
    rw [lastCut, lastCut, ite_eq_left (lift_position w hi'), ite_eq_left hi',
      upper_shift hb' hp hi', P_link, hr, Nat.add_sub_add_left, mul_assoc]
  rw [lastCut, lastCut, ite_eq_right (mt (shift_present hb').mp hi'),
    ite_eq_right hi', mul_zero]

theorem lastCut_head (h : Present y d) (hb : 2*(w.order+d) ≤ (link w y).order) :
    lastCut P (link w y) (w.order+d) w.order = w.P * complete d (product y d) := by
  have hwy : w.order ≤ y.order := by rw [order_link] at hb; omega
  have hr : ratio (link w y) w.order (w.order+d) = product y d := by
    simp [ratio, product, (shift_identify hb h).1, (link_identify hwy).1]
  rw [lastCut, ite_eq_left (at_link ..), upper_first hwy, hr, Nat.add_sub_cancel_left]

theorem lastCut_none (hw : w.order ≤ y.order) (hp : 0 < i) (hi : i < w.order) (j : ℕ) :
    lastCut P (link w y) j i = 0 := by
  have hn : ¬Present (link w y) i :=
    fun h => hi.not_ge (descend_position h hp (by rw [order_link]; omega) hw).1
  rw [lastCut, ite_eq_right hn]

theorem lastCut_sum (h : Present y d) (hd : 0 < d)
    (hb : 2*(w.order+d) ≤ (link w y).order) :
    ∑ i ∈ Icc 1 (w.order+d-1), lastCut P (link w y) (w.order+d) i =
      w.P * complete d (product y d) + w.P * ∑ i ∈ Icc 1 (d-1), lastCut Q y d i := by
  rw [trim_sum _ w.order_pos (by omega), lastCut_head h hb,
    show w.order+d-1-w.order = d-1 by omega, mul_sum]
  · congr 1
    exact sum_congr rfl fun i hi => lastCut_extend h hb (mem_Icc.mp hi).1
      ((mem_Icc.mp hi).2.trans (Nat.sub_le _ _))
  exact fun _ hp hi => lastCut_none (by rw [order_link] at hb; omega) hp hi _

theorem complete_pair (j : ℕ) (f g : R) : complete j (f+g) = complete j f + complete j g := by
  simp [complete, layer, mul_add, sum_add_distrib]

theorem close_recurrence (h : Present x j) (hp : 0 < j)
    (he : (upper x j).P = product x j + ∑ i ∈ Icc 1 (j-1), lastCut P x j i) :
    (upper x j).Q = product x j + complete j (product x j) +
      ∑ i ∈ Icc 1 (j-1), lastCut Q x j i := by
  rw [Q_eq, U, h.upper_order hp, he, complete_pair, complete_sum, add_add_add_comm,
    ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ hi => lastCut_restore (mem_Icc.mp hi).1
    ((mem_Icc.mp hi).2.trans (Nat.sub_le _ _))

/-- Equation (pathrec). The product alone represents the case without
a cut on the path. The summand classifies the last such cut. -/
theorem pathrec (h : Present x j) (hp : 0 < j) (hb : 2*j ≤ x.order) :
    (upper x j).P = product x j + ∑ i ∈ Icc 1 (j-1), lastCut P x j i := by
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    obtain ⟨y, hy, ho⟩ := exists_large_child h hp
    obtain ⟨w, rfl⟩ := link_of_child hy
    have hw : w.order ≤ j := by rw [order_link] at ho; omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hw
    have hwy : w.order ≤ y.order := by rw [order_link] at hb; omega
    by_cases hz : d = 0
    · subst d
      rw [Nat.add_zero, upper_first hwy, sum_eq_zero, add_zero]
      · simp [product, (link_identify hwy).1, off]
      intro i hi
      obtain ⟨h1, h2⟩ := mem_Icc.mp hi
      exact lastCut_none hwy h1 (by omega) _
    have hd := Nat.pos_of_ne_zero hz
    have h' := (shift_present hb).mp h
    have hp' := w.order_pos
    have hh := ih d (by omega) h' hd (by rw [order_link] at hb; omega)
    have he : product (link w y) (w.order+d) = w.P * product y d := by
      rw [product, (shift_identify hb h').1, off, product]
    rw [upper_shift hb hd h', P_link, close_recurrence h' hd hh,
      he, lastCut_sum h' hd hb, mul_add, mul_add, add_assoc]

end StanleyM3.Path
