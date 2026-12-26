module
public import StanleyM3.Connected.Unmarked

/-! The unmarked leading coefficient at a hypothetical direct branch. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e i j k b : ℕ} {l h u v : Multiset RTree} {x : RTree}

structure Direct (a m s r : ℕ) (l h u v : Multiset RTree) : Prop where
  pair : Pair a m s l h u v
  prepared : Prepared a r l h u v
  occurs : ∃ y ∈ u, y.order = r

def smallHead (k : ℕ) (u v : Multiset RTree) := (xi (forest u-forest v)).coeff k

/-- If the alternating sum has t-degree at most s, all powers below m-b
disappear for b marked factors. -/
theorem alternating_low (q : Pair a m s l h u v) (hr : r ≤ a)
    (hd : (alternating m (Lmark a r e b k l h u v)).natDegree ≤ s)
    (hj : j+b < m) : Lmark a r e b k l h u v j = 0 := by
  ext i
  rw [coeff_zero]
  by_contra hn
  have h := (mark_window q hn).1
  have hi := (le_natDegree_of_ne_zero (alternating_ne q (by omega) hn)).trans hd
  have ha := Nat.mul_le_mul_right a (show j+b ≤ m-1 by omega)
  rw [Nat.add_mul,Nat.mul_comm j a] at ha
  have := Nat.mul_le_mul_left b hr
  omega

namespace Direct
variable (w : Direct a m s r l h u v)
include w

theorem sizes : 0 < r ∧ r < a ∧ a < 2*r ∧ r ≤ s := by
  obtain ⟨y,hy,hyo⟩ := w.occurs
  have h := w.pair.room w.prepared.layers
  exact ⟨y.order_pos.trans_eq hyo,hyo.symm.trans_lt (w.pair.smallL y hy),by omega,
    hyo.symm.trans_le ((order_le_total hy).trans_eq w.pair.totL)⟩

theorem degree_le (hx : x ∈ l) : rowDegree x h ≤ s := by
  obtain ⟨y,hy,hyo⟩ := w.occurs
  exact row_degree_le w.pair w.prepared hy hyo hx

theorem unmarked_zero (hx : x ∈ l) (hj : j < m) :
    (xi (col a l h u v j)).coeff (rowOrder x h) = 0 := by
  have hd : (alternating m (Lmark a r 0 0 (rowOrder x h) l h u v)).natDegree ≤ s := by
    rw [(unmarked_first w.pair hx r 0).2,natDegree_neg,row_degree w.pair hx]
    exact w.degree_le hx
  have h := alternating_low w.pair w.sizes.2.1.le hd (show j+0 < m from hj)
  rwa [Lmark,J_zero] at h

theorem head_sign (hx : x ∈ l) :
    smallHead (rowOrder x h) u v * (-1)^m = -rowProduct x h := by
  have ht := (unmarked_first w.pair hx r 0).2
  rw [alternating_top (fun j hj => by rw [Lmark,J_zero,w.unmarked_zero hx hj]),
    Lmark,J_zero,w.pair.col_top] at ht
  exact ht

theorem head_ne (hx : x ∈ l) : smallHead (rowOrder x h) u v ≠ 0 := by
  have h := row_nonzero w.pair hx
  exact left_ne_zero_of_mul ((w.head_sign hx).trans_ne (neg_ne_zero.mpr h))

theorem head_degree (hx : x ∈ l) :
    (smallHead (rowOrder x h) u v).natDegree = rowDegree x h := by
  have he := congrArg natDegree (w.head_sign hx)
  rwa [natDegree_mul (w.head_ne hx) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
    natDegree_pow,natDegree_neg,natDegree_one,mul_zero,add_zero,natDegree_neg,
    row_degree w.pair hx] at he

theorem degree_lower (hx : x ∈ l) : s-r < rowDegree x h := by
  by_contra! he
  have hw := w.head_ne hx
  have hn := leadingCoeff_ne_zero.mpr hw
  change (smallHead _ _ _).coeff (smallHead _ _ _).natDegree ≠ 0 at hn
  rw [w.head_degree hx,smallHead,coeff_xi,w.prepared.vanish_at w.pair w.sizes.2.1
    (by have := w.sizes; omega),map_zero,coeff_zero] at hn
  exact hn rfl

end Direct
end StanleyM3.Connected

