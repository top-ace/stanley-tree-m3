module
public import StanleyM3.Connected.ZeroMark

/-! The linear mark at scale zero. The root now moves at first order,
but the unmarked leading term has only its top column, so that the
chain-rule correction is explicit. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r i j : ℕ} {l h u v : Multiset RTree} {x : RTree}

namespace Direct
variable (w : Direct a m s r l h u v)
include w

theorem unmarked_low (hx : x ∈ l) (hj : j ≤ m) :
    X^(rowOrder x h) ∣ xi (col a l h u v j) := by
  simpa only [J_zero] using (unmarked_first w.pair hx r 0).1 j hj

theorem correction (hx : x ∈ l) :
    At (J r 0 1 (subst a (-tailQ x) (delta l h u v)) -
      along a m r 0 1 l h u v (-tailQ x)) (rowOrder x h)
      (-(rowProduct x h * C ((m:ℚ)*epsilon r x))) := by
  rw [delta_sum w.pair,map_sum,along,← Finset.sum_sub_distrib]
  simp only [J_one_mul,add_sub_cancel_left]
  constructor
  · apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_left (w.unmarked_low hx
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) _
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [coeff_first_left (w.unmarked_low hx le_rfl),w.pair.col_top,slope_power,
      mul_left_comm,← neg_mul,← w.head_sign hx,smallHead]
    ring
  intro j hj hne
  have hj' := Finset.mem_range.mp hj
  rw [coeff_first_left (w.unmarked_low hx (by omega)),w.unmarked_zero hx (by omega),zero_mul]

theorem linear (hx : x ∈ l) :
    RowsLow a m r 0 1 (rowOrder x h) l h u v ∧
    alternating m (Lmark a r 0 1 (rowOrder x h) l h u v) =
      -rowMark r 0 1 x h + rowProduct x h * C ((m:ℚ)*epsilon r x - countR r v) := by
  have hs := (w.root_first hx).sub (w.correction hx)
  rw [sub_sub_cancel] at hs
  obtain ⟨h₀,h₁⟩ := along_first w.pair (xi_root_zero x) hs
  refine ⟨h₀,?_⟩
  rw [h₁,map_sub]
  ring

theorem mark_strict (hx : x ∈ l) :
    Shorter (rowMark r 0 1 x h) (rowDegree x h) :=
  (jet_product w hx (w.aligned_zero hx) (b := h) (fun _ hz => hz)).2.strict

theorem linear_low (hx : x ∈ l) (hj : j+1 < m) :
    Lmark a r 0 1 (rowOrder x h) l h u v j = 0 := by
  apply alternating_low w.pair w.sizes.2.1.le _ hj
  rw [(w.linear hx).2]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_neg]
    exact (w.mark_strict hx).le.trans (w.degree_le hx)
  apply natDegree_mul_le.trans
  rw [row_degree w.pair hx,natDegree_C,add_zero]
  exact w.degree_le hx

theorem marked_small (hx : x ∈ l) :
    X^(rowOrder x h) ∣ J r 0 1 (forest u-forest v) := by
  rw [← w.pair.col_top]
  exact (w.linear hx).1 m le_rfl

/-- Equality of the two direct counts also follows from marked
divisibility, without using a logarithmic derivative. -/
theorem count_eq : countR r u = countR r v := by
  obtain ⟨x,hx⟩ := w.pair.exists_left
  have hz := X_pow_dvd_iff.mp (w.marked_small hx) 0 (row_positive w.pair hx)
  rw [map_sub,coeff_sub,
    forest_count (show ∀ y ∈ u, y.order ≤ r from
      fun y hy => w.prepared.small y (Multiset.mem_add.mpr (.inl hy))),
    forest_count (show ∀ y ∈ v, y.order ≤ r from
      fun y hy => w.prepared.small y (Multiset.mem_add.mpr (.inr hy))),
    sub_eq_zero,C_inj,Nat.cast_inj] at hz
  exact hz

end Direct
end StanleyM3.Connected

