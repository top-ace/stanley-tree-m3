module
public import StanleyM3.Connected.StrongWindow

/-! Split off the smaller-branch product. Instead of expanding elementary
symmetric functions, the original weight bound on a coefficient of the
large product yields the exact t-degree bounds after differentiation. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e b k i j : ℕ} {l h u v : Multiset RTree} {x : RTree}

def large (a j : ℕ) (l : Multiset RTree) : R := (M3.mark a (forest l)).coeff j

theorem split_column (q : Pair a m s l h u v) (j : ℕ) :
    col a l h u v j = (large a j l-large a j h)*forest u +
      (forest u-forest v)*large a j h := by
  rw [col,delta,map_sub,coeff_sub,marked_product q.smallL,marked_product q.smallR]
  unfold large
  ring

theorem large_bound (q : Pair a m s l h u v) (j : ℕ) :
    (wt (large a j l-large a j h)).natDegree ≤ (m-j)*a := by
  have hb : (wt (forest l-forest h)).natDegree ≤ m*a := by
    rw [map_sub]
    apply (natDegree_sub_le ..).trans
    apply max_le
    · exact (forest_bound l).1.trans_eq (by rw [total_equal q.left,q.lenL])
    exact (forest_bound h).1.trans_eq (by rw [total_equal q.right,q.lenR])
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [large,large,← coeff_sub,← map_sub]
  rw [Nat.sub_mul] at hi
  exact coeff_bound hb (by rw [Nat.mul_comm a j]; omega)

theorem large_next (q : Pair a m s l h u v) :
    large a (m-1) h = (h.map tailQ).sum := by
  rw [large,← q.lenR,marked_second q.right (by rw [q.lenR]; have := q.three; omega)]

theorem xi_large_next (q : Pair a m s l h u v) :
    (xi (large a (m-1) h)).coeff 0 = (m : ℚ[X]) := by
  rw [large_next q,← q.lenR]
  clear q
  induction h using Multiset.induction_on with
  | empty => simp
  | @cons y h ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,map_add,coeff_add,xi_tail_zero,ih,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_comm]

theorem first_bound (q : Pair a m s l h u v) :
    (wt (large a (m-1) l - large a (m-1) h)).natDegree ≤ a := by
  have hp := q.three
  have hh := large_bound q (m-1)
  rwa [show m-(m-1) = 1 by omega,one_mul] at hh

theorem second_bound (q : Pair a m s l h u v) :
    (wt (large a (m-2) l - large a (m-2) h)).natDegree ≤ 2*a := by
  have hp := q.three
  have hh := large_bound q (m-2)
  rwa [show m-(m-2) = 2 by omega] at hh

namespace Trial
variable (w : Trial a m s r e l h u v x)
include w

theorem smaller : Flat r e (rowOrder x h) (forest u-forest v) := by
  rw [← w.pair.col_top]
  exact w.columns le_rfl

theorem larger (hj : j ≤ m) :
    Flat r e (rowOrder x h) (large a j l-large a j h) := by
  have hh := (w.columns hj).sub (w.smaller.mul (large a j h))
  rw [split_column w.pair,add_sub_cancel_right] at hh
  exact hh.cancel_unit w.positive ((xi_forest_zero u).trans_ne one_ne_zero)

theorem row_effect (hj : j ≤ m) (hb : b ≤ 2) :
    Lmark a r e b (rowOrder x h) l h u v j =
    (J r e b (large a j l-large a j h)).coeff (rowOrder x h) +
      Lmark a r e b (rowOrder x h) l h u v m * (xi (large a j h)).coeff 0 := by
  rw [Lmark,Lmark,w.pair.col_top,split_column w.pair j,map_add,coeff_add,
    (w.larger hj).mul_coeff w.positive hb,xi_forest_zero,mul_one,
    w.smaller.mul_coeff w.positive hb]

theorem next_effect (hb : b ≤ 2) :
    Lmark a r e b (rowOrder x h) l h u v (m-1) =
    (J r e b (large a (m-1) l-large a (m-1) h)).coeff (rowOrder x h) +
      Lmark a r e b (rowOrder x h) l h u v m * (m:ℚ[X]) := by
  rw [w.row_effect (Nat.sub_le m 1) hb,xi_large_next w.pair]

end Trial
end StanleyM3.Connected

