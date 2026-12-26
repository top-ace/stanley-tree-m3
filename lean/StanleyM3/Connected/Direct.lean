module
public import StanleyM3.Connected.LinearColumn

/-! §2, Lemma (direct). Compare the top t-degree in the linear marked
coefficient. The two counts differ by the factor m. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r : ℕ} {l h u v : Multiset RTree} {x y : RTree}

theorem alternating_last {f : ℕ → ℚ[X]} (hm : 1 ≤ m)
    (hl : ∀ j, j+1 < m → f j = 0) :
    alternating m f = f (m-1)*(-1)^(m-1) + f m*(-1)^m := by
  rw [alternating,Finset.sum_range_succ]
  have he : (∑ j ∈ Finset.range m, f j * (-1)^j) = alternating (m-1) f := by
    rw [alternating,Nat.sub_add_cancel hm]
  rw [he,alternating_top (fun j hj => hl j (by omega))]

namespace Direct
variable (w : Direct a m s r l h u v)
include w

theorem leading_sign (hx : x ∈ l) :
    (smallHead (rowOrder x h) u v).coeff (rowDegree x h) * (-1:ℚ)^(m-1) =
      (rowProduct x h).coeff (rowDegree x h) := by
  have hh := congrArg (fun f : ℚ[X] => f.coeff (rowDegree x h)) (w.head_sign hx)
  rw [coeff_sign,coeff_neg] at hh
  have hm := w.pair.three
  have he : (-1:ℚ)^m = (-1)^(m-1) * (-1) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [he,← mul_assoc,mul_neg_one,neg_inj] at hh
  exact hh

theorem top_comparison (hx : x ∈ l) :
    (rowProduct x h).coeff (rowDegree x h) *
      ((m:ℚ)*(epsilon r x - countR r u)) =
    (rowProduct x h).coeff (rowDegree x h) *
      ((m:ℚ)*epsilon r x - countR r u) := by
  have hm := w.pair.three
  have hh := congrArg (fun f : ℚ[X] => f.coeff (rowDegree x h)) (w.linear hx).2
  rw [alternating_last (by omega) (fun _ hj => w.linear_low hx hj),
    coeff_add,coeff_sign,coeff_sign,w.linear_top_zero hx,zero_mul,add_zero,
    w.linear_next_coeff hx,mul_right_comm,w.leading_sign hx,
    coeff_add,coeff_neg,(w.mark_strict hx).coeff,neg_zero,zero_add,coeff_mul_C,
    ← w.count_eq] at hh
  exact hh

theorem impossible : False := by
  obtain ⟨x,hx⟩ := w.pair.exists_left
  have hn : (rowProduct x h).coeff (rowDegree x h) ≠ 0 := by
    rw [← row_degree w.pair hx]
    exact leadingCoeff_ne_zero.mpr (row_nonzero w.pair hx)
  have he := mul_left_cancel₀ hn (w.top_comparison hx)
  have hzero : ((m:ℚ)-1)*(countR r u : ℚ) = 0 := by linear_combination -he
  have h₁ : (m:ℚ)-1 ≠ 0 := sub_ne_zero.mpr (by
    have hm := w.pair.three
    exact_mod_cast (show m ≠ 1 by omega))
  exact mul_ne_zero h₁ (Nat.cast_ne_zero.mpr w.count_pos.ne') hzero

end Direct

/-- A direct smaller branch of order r is impossible at a prepared level.
The conclusion also covers a common smaller forest. -/
theorem direct (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hy : y ∈ u+v) : y.order ≠ r := by
  intro he
  rcases Multiset.mem_add.mp hy with hy|hy
  · exact Direct.impossible ⟨q,hp,y,hy,he⟩
  have hs : Prepared a r h l v u := by
    refine ⟨?_,?_,?_⟩
    · rw [add_comm]; exact hp.small
    · rw [add_comm]; exact hp.layers
    · rw [add_comm]; exact hp.marked
  exact Direct.impossible ⟨q.swap,hs,y,hy,he⟩

theorem small_below (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (y : RTree) (hy : y ∈ u+v) : y.order < r :=
  lt_of_le_of_ne (hp.small y hy) (direct q hp hy)

end StanleyM3.Connected

