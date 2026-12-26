module
public import StanleyM3.Path.PairDerivative
public import Mathlib.Data.Nat.Choose.Cast

/-! The two-cut identities of §2. For distinct orders the mixed coefficient
already counts unordered cuts once. For two equal orders the second partial
derivative counts both orderings. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree Centroid

variable {x : RTree} {v w r : ℕ}

def quadratic (x : RTree) (v w : ℕ) : ℚ :=
  x.Q.coeff (Finsupp.single v 1 + Finsupp.single w 1)

theorem tally_formula (x : RTree) (v w : ℕ) :
    tally (descendants x) v w = (number x v : ℚ) * number x w -
    (if v = w then (number x v : ℚ) else 0) - nested x v w - nested x w v +
    nested x (v+w) v + nested x (v+w) w := rfl

theorem second_short (hv : 0 < v) (hw : 0 < w) (h : v + w < x.order) :
    quadratic x v w * (if v = w then 2 else 1) = tally (descendants x) v w := by
  rw [quadratic, ← second_coeff, second_Q x hv hw, tally_below, ite_eq_right h.ne, add_zero]

/-- Equation (nest), off the diagonal. -/
theorem nest (hw : 0 < w) (hvw : w < v) (h : v + w < x.order) :
    quadratic x v w = (number x v : ℚ) * number x w - nested x v w +
      nested x (v+w) v + nested x (v+w) w := by
  have he := second_short (hw.trans hvw) hw h
  rwa [tally_formula, ite_eq_right hvw.ne', ite_eq_right hvw.ne', mul_one,
    nested_zero_inner hvw.le, Nat.cast_zero, sub_zero, sub_zero] at he

/-- Equation (nest), including repeated component sizes. -/
theorem nest_diagonal (hr : 0 < r) (h : 2 * r < x.order) :
    quadratic x r r = ((number x r).choose 2 : ℚ) + nested x (2*r) r := by
  have he := second_short hr hr (show r + r < x.order by omega)
  rw [tally_formula, ite_eq_left rfl, ite_eq_left rfl, nested_zero_inner le_rfl,
    Nat.cast_zero, sub_zero, sub_zero] at he
  rw [Nat.cast_choose_two, two_mul]
  apply mul_right_cancel₀ (show (2 : ℚ) ≠ 0 by decide)
  rw [he]
  ring

/-- Distinct proper subtrees of the given orders must be nested if
their orders sum to at least the order of the ambient tree. -/
theorem forced_nesting (hw : 0 < w) (hvw : w < v) (h : x.order ≤ v + w) :
    nested x v w = number x v * number x w := by
  have he := second_P x (hw.trans hvw) hw
  rw [second_P_zero h, tally_formula, ite_eq_right hvw.ne',
    nested_zero_inner hvw.le, nested_zero_outer h, nested_zero_outer h,
    Nat.cast_zero, sub_zero, sub_zero, add_zero, add_zero] at he
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul]
  exact (sub_eq_zero.mp he.symm).symm

end StanleyM3.Path
