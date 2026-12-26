module
public import StanleyM3.Three.MixedCompletion

/-! Complete the cubic monomials at complementary positions. When
one position is b its multiplicity changes both resulting terms by
the same factor. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_comm)
variable {g : ℕ → ℚ[X]} {w : ℕ} {H : R}

namespace CubicRow
variable (r₀ : CubicRow a b n w l h u v g H)
include r₀

theorem above {j} (hi : j ∈ window a b) : 1 < j :=
  (earlier_window a b).above r₀.half r₀.pos _ hi

theorem main (hi : i ≤ b) :
    slice w (pderiv (a-i) (pd (a-b) 2 (delta l h u v))) =
      (if i = b then 6 else 2) * (g i * clearMarks H) := by
  have hb := r₀.half
  have hp := in_window hb hi
  rw [slice,pd_mixed_extract (earlier_window ..) hb r₀.pos hp,r₀.value,
    cubic_clear (r₀.above (in_window hb le_rfl)),linear_derivative hb r₀.pos hp,
    Nat.sub_sub_self (by omega)]
  simp only [show a-i=a-b ↔ i=b by omega]

theorem raw_limit (q : Alpha a 3 s c k l h u v) (hi : i ≤ b) (hg : g i ≠ 0) :
    2*a+s < 2*(a-b)+(a-i)+w := by
  by_contra! hn
  have hv := raw_vanish (m := 2) (b := a-b) (i := a-i) (w := w)
    (agree_sub.mpr q.interval) (by omega)
  rw [← delta,r₀.main hi] at hv
  exact mul_ne_zero (by split <;> norm_num) (mul_ne_zero hg r₀.ne) hv

theorem residual_low (hi : i ≤ b) (hj : j ≤ b) :
    X^w ∣ geom (pderiv (a-j) (pderiv (a-i) (pd (a-b) 2 (delta l h u v)))) := by
  have hi' := in_window r₀.half hi
  have hj' := in_window r₀.half hj
  have hb := in_window r₀.half le_rfl
  apply X_pow_dvd_iff.mpr
  intro t ht
  rw [← clear_coeff (S := window a b) (fun _ h => r₀.above h),
    ← free_pd hj' (r₀.above hj'),← free_pd hi' (r₀.above hi'),
    ← free_pd_iter hb (r₀.above hb),X_pow_dvd_iff.mp r₀.low t ht,
    pd_zero_poly,map_zero,map_zero,map_zero]

theorem remaining (hi : i ≤ b) (hj : j ≤ b) (hi' : i ≠ b) (hj' : j ≠ b) :
    slice w (pderiv (a-j) (pderiv (a-i) (pd (a-b) 1 (delta l h u v)))) = 0 := by
  have hi'' := in_window r₀.half hi
  have hj'' := in_window r₀.half hj
  have hb := in_window r₀.half le_rfl
  rw [slice,← clear_coeff (S := window a b) (fun _ h => r₀.above h),
    ← free_pd hj'' (r₀.above hj''),← free_pd hi'' (r₀.above hi''),
    ← free_pd_iter hb (r₀.above hb),r₀.value,pd_succ,pd_zero]
  exact fewer (r₀.above hb) (by have := r₀.half;omega) (by have := r₀.half;omega) _

theorem complement (q : Alpha a 3 s c k l h u v) (hi : i ≤ b) (hj : j ≤ b)
    (hn : 3*a+s+1 = 2*(a-b)+(a-i)+(a-j)+w) : g i+g j = 0 := by
  have hb := r₀.half
  have he := completion_two (zero_delta q.toPair)
    (by omega : 0 < a-b) (by omega : 0 < a-i) (by omega : 0 < a-j) hn
    (r₀.residual_low hi hj)
  apply mul_right_cancel₀ r₀.ne
  by_cases h₁ : i = b
  · subst i
    rw [← pd_succ,r₀.main hj,r₀.main le_rfl,ite_eq_left rfl,Nat.cast_ofNat] at he
    by_cases h₂ : j = b
    · subst j
      rw [ite_eq_left rfl] at he
      apply mul_left_cancel₀ (by norm_num : (12:ℚ[X]) ≠ 0)
      linear_combination he
    rw [ite_eq_right h₂] at he
    apply mul_left_cancel₀ (by norm_num : (6:ℚ[X]) ≠ 0)
    linear_combination he
  by_cases h₂ : j = b
  · subst j
    rw [pderiv_comm (a-b) (a-i),← pd_succ,r₀.main hi,r₀.main le_rfl,ite_eq_left rfl,
      ite_eq_right h₁,Nat.cast_ofNat] at he
    apply mul_left_cancel₀ (by norm_num : (6:ℚ[X]) ≠ 0)
    linear_combination he
  rw [r₀.remaining hi hj h₁ h₂,mul_zero,zero_add,r₀.main hi,r₀.main hj,
    ite_eq_right h₁,ite_eq_right h₂] at he
  apply mul_left_cancel₀ (two_ne_zero : (2:ℚ[X]) ≠ 0)
  linear_combination he

end CubicRow
end StanleyM3.Three

