module
public import StanleyM3.Pairing.MissingProfiles

/-! The three entries of the quadratic row in the translated
coordinates. Ordered derivatives retain the factor two. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ}

namespace Missing
variable (w : Missing a s k j b t n l h u)
include w

theorem constant_block (hi : Prior l h k i) :
    block a 3 k j (k-n) i l h 2 1 0 = -2*deltaAt k l h (paidHead k j n) 1 := by
  have he := w.test hi (q := 1) (by decide) 0
  rw [w.mixed_zero_base,(WeightAt.zero _).value,profile_one,scalar,map_zero,zero_mul,
    add_zero,add_zero,one_pow,one_mul] at he
  apply mul_left_cancel₀ (by norm_num : (3:R) ≠ 0)
  linear_combination -he

theorem linear_block (hi : Prior l h k i) (hj : j ≤ k+n) :
    block a 3 k j (k-n) i l h 2 1 1 = 4*deltaAt k l h (paidHead k j n) 1 := by
  have he := w.test hi (q := 1) (by decide) 1
  rw [w.mixed_one hj,profile_one,scalar,map_one,one_mul,w.constant_block hi,
    show 3-1=2 by decide] at he
  apply mul_left_cancel₀ (by norm_num : (3:R) ≠ 0)
  linear_combination he

theorem mixed_square :
    2 * layer (mixedCoeff l h (offset k 0) (paidMark k j n) 2) (3*k) =
      layer (bracket l h (fun z => paidMark k j n z ^ 2)) (3*k) := by
  rw [← two_layer,mixedCoeff,coeff_sub,coeff_three _ w.lenL,coeff_three _ w.lenR,
    mul_sub,mul_neg,mul_neg,sel_two,sel_two,sub_eq_zero.mp w.paid_sum,bracket]
  congr 1
  ring

theorem square_block (hi : Prior l h k i) :
    block a 3 k j (k-n) i l h 2 2 0 = 2*deltaAt k l h (paidHead k j n) 2 -
      layer (bracket l h (fun z => paidMark k j n z ^ 2)) (3*k) := by
  have he := w.test hi (q := 2) (by decide) 0
  rw [profile_two,scalar,map_zero,add_zero,one_pow,one_mul] at he
  rw [← w.mixed_square]
  apply mul_left_cancel₀ (by norm_num : (3:R) ≠ 0)
  linear_combination he

theorem earlier_room : k+n ≤ j+s := by
  have := w.room3
  unfold earlierIndex at this
  omega

theorem positive_cost (hn : n < k) : False := by
  obtain ⟨D⟩ := has_deck w.toPair
  apply w.varies hn (w.probe.affine_constant D w.toUnmatched (w.affine D) _)
  by_contra hd
  rcases le_or_gt j (k+n) with hj|hj
  · have hb := w.stageJ.block_interval (by omega) w.zero_prior.1
      (q := 1) (n := 2) (d := 1) (by decide) (by decide)
      (by rw [w.linear_block w.zero_prior hj];exact mul_ne_zero (by norm_num) hd)
    have := w.earlier_room
    have := w.nk
    omega
  have hb := w.stageJ.block_interval (by omega) w.prior.1
    (q := 1) (n := 2) (d := 0) (by decide) (by decide)
    (by rw [w.constant_block w.prior]; exact mul_ne_zero (by norm_num) hd)
  unfold earlierIndex at hb
  omega

theorem full : n = k := le_antisymm w.nk (le_of_not_gt w.positive_cost)

end Missing
end StanleyM3.Pairing

