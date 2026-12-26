module
public import StanleyM3.HighCol.Distinct

/-! Transfer the common leading evaluation of a centroid comparison to
both arrays of cross differences. The statement permits a free secondary
mark, so the constant term of a smaller product need only be nonzero. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree M3

variable {a m s w : ℕ} {l h u v : Multiset RTree} {φ : R →ₐ[ℚ] R[X]} {b : R}

def scaled (φ : R →ₐ[ℚ] R[X]) (x : RTree) : R[X] := φ (tailQ x)

theorem factor_image (φ : R →ₐ[ℚ] R[X]) (ha : ∀ x ∈ l, x.order = a) :
    (mark a (forest l)).map φ.toRingHom = factors (scaled φ) l := by
  induction l using Multiset.induction_on with
  | empty => simp [factors]
  | cons x l ih =>
    rw [forest_cons, map_mul, Polynomial.map_mul, marked_Q (ha _ (by simp)),
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, factors_cons,
      ih (fun y hy => ha _ (Multiset.mem_cons_of_mem hy))]
    rfl

theorem transformed_difference (q : Pair a m s l h u v) (φ : R →ₐ[ℚ] R[X]) :
    transformed a l h u v φ =
      difference (scaled φ) l h (φ (forest u)) (φ (forest v)) := by
  rw [transformed, delta, map_sub, map_mul, map_mul, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_mul, factor_image φ q.left, factor_image φ q.right,
    mark_low (HFT.forest_low q.smallL), mark_low (HFT.forest_low q.smallR),
    Polynomial.map_C, Polynomial.map_C]
  rfl

theorem small_unit (hφ : Graded φ) (u : Multiset RTree) :
    (φ (forest u)).coeff 0 ≠ 0 := by
  have e := hφ.comm (forest u) 0 0
  rw [(forest_bound u).2, map_one, coeff_one, ite_eq_left rfl] at e
  intro hz
  rw [hz] at e
  simp [layer] at e

theorem transformed_ne (q : Pair a m s l h u v) (hφ : Graded φ)
    (hd : ∀ x ∈ l, ∀ y ∈ h, scaled φ y ≠ scaled φ x) :
    transformed a l h u v φ ≠ 0 := by
  obtain ⟨x, hx⟩ := q.exists_left
  have hn : cross (scaled φ) h x ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro he
    obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp he
    exact hd x hx y hy (sub_eq_zero.mp he)
  intro h0
  have he := congrArg (eval (-scaled φ x)) h0
  rw [transformed_difference q, difference_eval hx, eval_zero] at he
  exact mul_ne_zero hn (neg_ne_zero.mpr (fun e => small_unit hφ v (by rw [e, coeff_zero]))) he

theorem signal_of_pair (q : Pair a m s l h u v) (hφ : Graded φ)
    (hne : transformed a l h u v φ ≠ 0) (hb : layer b 0 ≠ 0) :
    ∃ w, Signal (difference (scaled φ) l h (φ (forest u)) (φ (forest v))) w (-b) := by
  obtain ⟨w, hlow, hh⟩ := q.inject_graded hφ hne
  rw [← transformed_difference q]
  refine ⟨w, (C_dvd_iff_dvd_coeff ..).mpr hlow, ?_⟩
  have hz : layer ((C (-b) : R[X]).coeff 0) 0 ≠ 0 := by
    rw [coeff_C_zero, show layer (-b) 0 = -layer b 0 by simp [layer], neg_ne_zero]
    exact hb
  apply q.eval_nonzero hφ hz (fun i _ hi => X_pow_dvd_iff.mp (hlow i) _ hi)
  by_contra! he
  apply hh
  rw [eval_eq_sum_range, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [poly_edge (X_pow_dvd_iff.mp (hlow i)), he i, zero_mul]

theorem rows_of_pair (q : Pair a m s l h u v) (hφ : Graded φ)
    (hd : ∀ x ∈ l, ∀ y ∈ h, scaled φ y ≠ scaled φ x)
    (hb : layer b 0 ≠ 0) (hf : ∀ x ∈ l+h, (scaled φ x).coeff 0 = b) :
    ∃ w, Rows (scaled φ) l h w ∧ Rows (scaled φ) h l w := by
  obtain ⟨w, hs⟩ := signal_of_pair q hφ (transformed_ne q hφ hd) hb
  have hs' := hs.neg
  rw [← difference_swap] at hs'
  refine ⟨w, rows_of_signal hs (small_unit hφ v) ?_, rows_of_signal hs' (small_unit hφ u) ?_⟩
  · intro x hx
    rw [coeff_neg, hf x (Multiset.mem_add.mpr (.inl hx))]
  intro x hx
  rw [coeff_neg, hf x (Multiset.mem_add.mpr (.inr hx))]

end StanleyM3.HighCol
