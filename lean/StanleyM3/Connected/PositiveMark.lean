module
public import StanleyM3.Connected.ColumnChange

/-! The improved intervals force the first two marked derivatives at the
genuine root to vanish. The product estimates then lower the mark scale. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e b i j : ℕ} {l h u v : Multiset RTree} {x : RTree}

theorem coeff_sign (f : ℚ[X]) (m i : ℕ) :
    (f * (-1)^m).coeff i = f.coeff i * (-1)^m := by
  rw [show (-1:ℚ[X])^m = C ((-1:ℚ)^m) by simp,coeff_mul_C]

namespace Trial
variable (w : Trial a m s r e l h u v x)
include w

theorem next_zero (hb : b ≤ 2) :
    Lmark a r e b (rowOrder x h) l h u v (m-1) = 0 := by
  ext i
  rw [coeff_zero]
  by_contra hn
  have hh := w.strict_window hb hn
  have hr := w.sizes
  have hm : m*a = (m-1)*a+a := by
    have := w.pair.three
    exact (congrArg (· * a) (show m=m-1+1 by omega)).trans (Nat.succ_mul ..)
  have ht : (Lmark a r e b (rowOrder x h) l h u v m).coeff i = 0 := by
    by_contra ht
    have h := (mark_window w.pair ht).2
    rw [Nat.mul_comm a m] at h
    omega
  rw [w.next_effect hb,coeff_add,J_degree (first_bound w.pair) _ (by omega),
    coeff_mul_natCast,ht,zero_mul,zero_add] at hn
  exact hn rfl

theorem first_top : Lmark a r e 1 (rowOrder x h) l h u v m = 0 := by
  have hm := w.pair.three
  have hr := w.sizes
  have hh := w.first.2
  rw [alternating_top (fun j hj => by
    by_cases he : j = m-1
    · rw [he,w.next_zero (by decide)]
    exact w.first_low (by omega))] at hh
  ext i
  rw [coeff_zero]
  by_cases hi : a-r < i
  · have ht := w.next_effect (b := 1) (by decide)
    rw [w.next_zero (by decide)] at ht
    have he := congrArg (fun f : ℚ[X] => f.coeff i) ht
    rw [coeff_zero,coeff_add,J_degree (first_bound w.pair) _ (by omega),zero_add,
      coeff_mul_natCast] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (Nat.cast_ne_zero.mpr (by omega))
  have hd : i < (m-1)*(a-r) := by
    have h := Nat.mul_le_mul_right (a-r) (show 2 ≤ m-1 by omega)
    omega
  have ht := congrArg (fun f : ℚ[X] => f.coeff i) hh
  rw [coeff_sign,coeff_neg,X_pow_dvd_iff.mp w.estimates.missingFactor i hd,neg_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem second_top : Lmark a r e 2 (rowOrder x h) l h u v m = 0 := by
  have ht := w.next_effect (b := 2) (by decide)
  rw [w.next_zero (by decide),J_def,
    pd_vanish ((first_bound w.pair).trans_lt w.sizes.2.2.1),map_zero,mul_zero,coeff_zero,zero_add] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_right
    (Nat.cast_ne_zero.mpr (by have := w.pair.three; omega))

theorem second_next : Lmark a r e 2 (rowOrder x h) l h u v (m-2) = 0 := by
  ext i
  rw [coeff_zero]
  by_contra hn
  have hh := w.strict_window (by decide) hn
  have hr := w.sizes
  have hm : m*a = (m-2)*a+2*a := by
    have := w.pair.three
    exact (congrArg (· * a) (show m=m-2+2 by omega)).trans (Nat.add_mul ..)
  rw [w.row_effect (Nat.sub_le m 2) (by decide),w.second_top,zero_mul,add_zero,
    J_degree (second_bound w.pair) _ (by omega)] at hn
  exact hn rfl

theorem variations_zero : ∀ z ∈ h, variation r e x z = 0 := by
  have hm := w.pair.three
  have h1 : rowMark r e 1 x h = 0 := by
    have hh := w.first.2
    rw [alternating_top (fun j hj => by
      by_cases he : j = m-1
      · rw [he,w.next_zero (by decide)]
      exact w.first_low (by omega)),w.first_top,zero_mul,eq_comm,neg_eq_zero] at hh
    exact hh
  have h2 : rowMark r e 2 x h = 0 := by
    have hh := w.second.2
    rw [alternating_top (fun j hj => by
      by_cases h₁ : j = m-1
      · rw [h₁,w.next_zero (by decide)]
      by_cases h₂ : j = m-2
      · rw [h₂,w.second_next]
      exact w.second_low (by omega)),w.second_top,zero_mul,eq_comm,neg_eq_zero] at hh
    exact hh
  apply w.estimates.rigid
  rw [h1,h2,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0)]

end Trial

theorem Direct.aligned_zero (w : Direct a m s r l h u v) (hx : x ∈ l) :
    Aligned r 0 x h := by
  obtain ⟨e,he⟩ := exists_aligned r x h
  induction e with
  | zero => exact he
  | succ e ih =>
    have t : Trial a m s r (e+1) l h u v x := ⟨w,hx,Nat.succ_pos _,he⟩
    exact ih (he.descend t.variations_zero)

end StanleyM3.Connected

