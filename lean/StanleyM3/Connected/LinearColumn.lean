module
public import StanleyM3.Connected.LinearMark

/-! Divide out the common smaller-forest unit to first order. At scale
zero the derivative of that unit contributes the direct count. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r k : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {D H T B : R}

theorem linear_quotient (hh : (xi H).coeff 0 = 1)
    (h₀ : X^k ∣ xi (D*H + T*B)) (ht : X^k ∣ xi T)
    (h₁ : X^k ∣ J r 0 1 (D*H + T*B)) (ht' : X^k ∣ J r 0 1 T) :
    X^k ∣ xi D ∧ X^k ∣ J r 0 1 D := by
  rw [map_add,map_mul,map_mul] at h₀
  have hd₀ := dvd_sub h₀ (dvd_mul_of_dvd_left ht (xi B))
  rw [add_sub_cancel_right] at hd₀
  have hd := dvd_unit_cancel hd₀ hh
  rw [map_add,J_one_mul,J_one_mul] at h₁
  have he := dvd_sub h₁ (dvd_add (dvd_mul_of_dvd_left ht' (xi B))
    (dvd_mul_of_dvd_left ht (J r 0 1 B)))
  rw [add_sub_cancel_right] at he
  have hg := dvd_sub he (dvd_mul_of_dvd_left hd (J r 0 1 H))
  rw [add_sub_cancel_right] at hg
  exact ⟨hd,dvd_unit_cancel hg hh⟩

namespace Direct
variable (w : Direct a m s r l h u v)
include w

theorem larger_low (hx : x ∈ l) :
    X^(rowOrder x h) ∣ xi (large a (m-1) l-large a (m-1) h) ∧
    X^(rowOrder x h) ∣ J r 0 1 (large a (m-1) l-large a (m-1) h) := by
  have u₀ := w.unmarked_low hx (Nat.sub_le m 1)
  have u₁ := (w.linear hx).1 _ (Nat.sub_le m 1)
  rw [split_column w.pair] at u₀ u₁
  exact linear_quotient (xi_forest_zero u) u₀ (unmarked_top_low w.pair hx) u₁ (w.marked_small hx)

theorem larger_value (hx : x ∈ l) :
    (xi (large a (m-1) l-large a (m-1) h)).coeff (rowOrder x h) =
      -(smallHead (rowOrder x h) u v * (m : ℚ[X])) := by
  have hz := w.unmarked_zero hx (Nat.sub_lt (by have := w.pair.three; omega)
    (show 0 < 1 by decide))
  rw [split_column w.pair,map_add,map_mul,map_mul,coeff_add,
    coeff_first_left (w.larger_low hx).1,xi_forest_zero,mul_one,
    coeff_first_left (unmarked_top_low w.pair hx),xi_large_next w.pair] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem linear_next (hx : x ∈ l) :
    Lmark a r 0 1 (rowOrder x h) l h u v (m-1) =
      (J r 0 1 (large a (m-1) l-large a (m-1) h)).coeff (rowOrder x h) +
      Lmark a r 0 1 (rowOrder x h) l h u v m * (m:ℚ[X]) +
      smallHead (rowOrder x h) u v * C ((m:ℚ)*(epsilon r x - countR r u)) := by
  have hu := forest_count (show ∀ y ∈ u, y.order ≤ r from
    fun y hy => w.prepared.small y (Multiset.mem_add.mpr (.inl hy)))
  rw [Lmark,Lmark,w.pair.col_top,split_column w.pair,map_add,J_one_mul,J_one_mul,
    coeff_add,coeff_add,coeff_add,coeff_first_left (w.larger_low hx).2,
    coeff_first_left (w.larger_low hx).1,coeff_first_left (w.marked_small hx),
    coeff_first_left (unmarked_top_low w.pair hx),xi_forest_zero,mul_one,
    w.larger_value hx,hu,xi_large_next w.pair,w.eps_sum hx,smallHead]
  simp only [map_mul (C : ℚ →+* ℚ[X]),map_sub (C : ℚ →+* ℚ[X]),map_natCast]
  ring

theorem linear_top_zero (hx : x ∈ l) :
    (Lmark a r 0 1 (rowOrder x h) l h u v m).coeff (rowDegree x h) = 0 := by
  by_contra hn
  have hh := (mark_window w.pair hn).2
  rw [Nat.mul_comm a m] at hh
  have := w.degree_lower hx
  omega

theorem linear_next_coeff (hx : x ∈ l) :
    (Lmark a r 0 1 (rowOrder x h) l h u v (m-1)).coeff (rowDegree x h) =
      (smallHead (rowOrder x h) u v).coeff (rowDegree x h) *
        ((m:ℚ)*(epsilon r x - countR r u)) := by
  have ht := row_degree_gt w.pair w.prepared hx
  rw [w.linear_next hx,coeff_add,coeff_add,coeff_mul_natCast,w.linear_top_zero hx,
    J_degree (first_bound w.pair) _ (by omega),zero_mul,zero_add,zero_add,coeff_mul_C]

end Direct
end StanleyM3.Connected

