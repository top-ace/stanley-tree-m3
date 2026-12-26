module
public import StanleyM3.HighCol.Linear
public import StanleyM3.Path.Counts

/-! The ordinary linear part is the single-edge vector. Its coordinates
sum to the number of proper descendants, so an increase at the largest
varying index forces a strict decrease at another varying index. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree M3 StanleyM3.Path
open MvPolynomial (pderiv)
variable {d i j r n a h : ℕ} {F G H L : R} {x y : RTree}

def entry (d : ℕ) (x : RTree) : R[X] := cost d (tailQ x)

def lin (d : ℕ) (x : RTree) : R := (entry d x).coeff 1

theorem entry_zero (d : ℕ) (x : RTree) : (entry d x).coeff 0 = 1 := by
  change part d 0 _ = _
  rw [tailQ, part_sub, part_Q_zero, part_zero, MvPolynomial.constantCoeff_X, map_zero, sub_zero]

theorem entry_injective (ho : x.order = y.order) :
    entry d x = entry d y ↔ x = y := eval_tail_iff ho

theorem lin_sub (d : ℕ) (ho : x.order = y.order) :
    lin d x - lin d y = part d 1 (x.P-y.P) := by
  rw [lin, lin, ← coeff_sub, entry, entry, tail_diff ho]
  exact (near_P_one d x y).leading_Q ho

theorem deriv_P_const (d i : ℕ) (x : RTree) :
    part d 0 (pderiv i x.P) = (number x i : R) := by
  rw [part_zero, Centroid.single_deriv, number_coeff, map_natCast]

theorem deriv_Q_const (d : ℕ) (hi : i < x.order) :
    part d 0 (pderiv i x.Q) = (number x i : R) := by
  rw [part_zero, Centroid.single_deriv, Q_eq, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, number_coeff, Centroid.coeff_U, ite_eq_right hi.ne, add_zero, map_natCast]

theorem deriv_lin (hd : 0 < d) (hi : d ≤ i) (ho : x.order = y.order) :
    pderiv i (lin d x - lin d y) = (number x i : R) - number y i := by
  rw [lin_sub d ho, deriv_part hd hi, map_sub, part_sub, deriv_P_const, deriv_P_const]

theorem sum_number (x : RTree) : ∑ i ∈ Finset.range x.order, number x i = x.order - 1 := by
  have hs (s : Multiset ℕ) (h : ∀ i ∈ s, i < x.order) :
      ∑ i ∈ Finset.range x.order, s.count i = s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons j s ih =>
      have hj := h j (Multiset.mem_cons_self ..)
      have ht := ih fun i hi => h i (Multiset.mem_cons_of_mem hi)
      simp only [Multiset.count_cons, Finset.sum_add_distrib, ht, Multiset.card_cons]
      simp [hj]
  rw [show (fun i => number x i) = fun i => ((Centroid.descendants x).map order).count i from rfl,
    hs, Multiset.card_map, ← Centroid.card_descendants x, Nat.add_sub_cancel]
  intro i hi
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hi
  exact Centroid.descendant_lt hy

theorem negative_index (ho : x.order = y.order) (hr : r < x.order)
    (hr' : number y r < number x r)
    (hc : ∀ i, i < d ∨ r < i → number x i = number y i) :
    ∃ i, d ≤ i ∧ i < r ∧ number x i < number y i := by
  by_contra! h
  have hs : ∀ i, number y i ≤ number x i := by
    intro i
    rcases lt_trichotomy i r with hi | hi | hi
    · rcases lt_or_ge i d with hd | hd
      · exact (hc i (Or.inl hd)).ge
      exact h i hd hi
    · exact hi.symm ▸ hr'.le
    exact (hc i (Or.inr hi)).ge
  have he := Finset.sum_lt_sum (s := Finset.range x.order) (fun i _ => hs i)
    ⟨r, Finset.mem_range.mpr hr, hr'⟩
  rw [sum_number x, ho, sum_number y] at he
  exact lt_irrefl _ he

/-- Conditions on a normalized difference between presence and absence. -/
structure Shape (d r : ℕ) (L : R) : Prop where
  monic : pderiv r L = 1
  above : ∀ i, r < i → pderiv i L = 0
  rational : ∀ i, d ≤ i → ∃ c : ℚ, pderiv i L = MvPolynomial.C c
  negative : ∃ i, d ≤ i ∧ i < r ∧ ∃ c : ℚ, c < 0 ∧ pderiv i L = MvPolynomial.C c

theorem shape (hd : 0 < d) (hdr : d < r) (ho : x.order = y.order)
    (hr : r < x.order) (hx : number x r = 1) (hy : number y r = 0)
    (hc : ∀ i, i < d ∨ r < i → number x i = number y i) :
    Shape d r (lin d x - lin d y) := by
  have he (i : ℕ) (hi : d ≤ i) :
      pderiv i (lin d x - lin d y) = MvPolynomial.C ((number x i : ℚ) - number y i) := by
    rw [deriv_lin hd hi ho, map_sub, map_natCast, map_natCast]
  refine ⟨?_, ?_, fun i hi => ⟨_, he i hi⟩, ?_⟩
  · simp [deriv_lin hd hdr.le ho, hx, hy]
  · intro i hi
    rw [deriv_lin hd (hdr.trans hi).le ho, hc i (.inr hi), sub_self]
  obtain ⟨i, hi, hi', hi''⟩ := negative_index ho hr (by omega : number y r < number x r) hc
  exact ⟨i, hi, hi', _, sub_neg.mpr (Nat.cast_lt.mpr hi''), he i hi⟩

end StanleyM3.HighCol
