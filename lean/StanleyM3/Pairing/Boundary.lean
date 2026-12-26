module
public import StanleyM3.Pairing.DoubleMarks

/-! The exceptional endpoint is forced by the translated quadratic
row. Its required signed square is one half the product difference. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ}

namespace Missing
variable (w : Missing a s k j b t k l h u)
include w

theorem first_delta : 2 * deltaAt k l h (paidHead k j k) 1 = 3 * labelDelta k l h := by
  have he := w.linear_block w.zero_prior (by have := w.width3;omega)
  rw [Nat.sub_self,block_11,w.raw_forbidden.1,w.twice_k] at he
  apply mul_left_cancel₀ (two_ne_zero : (2:R) ≠ 0)
  linear_combination -he

theorem second_delta : 4 * deltaAt k l h (paidHead k j k) 2 = 3 * labelDelta k l h := by
  obtain ⟨D⟩ := has_deck w.toPair
  have he := w.probe.affine_relation D rfl (w.affine D)
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:R) ≠ 0) w.nonzero)
  linear_combination -4*he +
    (2*deltaAt k l h (paidHead k j k) 1 + 3*labelDelta k l h)*w.first_delta

theorem required_square :
    2 * layer (bracket l h (fun z => residual j k z ^ 2)) (3*k) = labelDelta k l h := by
  have he := w.square_block w.zero_prior
  have h₀ := w.constant_block w.zero_prior
  rw [Nat.sub_self] at h₀
  rw [Nat.sub_self,block_20,w.raw_forbidden.2,h₀,w.twice_top] at he
  have em (x : RTree) : paidMark k j k x = residual j k x := by
    rw [paidMark,scaled,Nat.sub_self,shift,pow_zero,one_mul]
  simp only [em] at he
  linear_combination 2*he + w.second_delta - 2*w.first_delta

theorem boundary : 2*j = 3*k := by
  apply w.width3.eq_of_not_lt
  intro hj
  obtain ⟨D⟩ := has_deck w.toPair
  have hz (z) (hz : z ∈ l+h) : (wt (residual j k z ^ 2)).natDegree ≤ 2*j := by
    rw [map_pow]; exact natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (w.residual_degree hz))
  have he := congrArg emb w.required_square
  rw [map_mul,← D.contrast_level,D.level_above hz hj,map_zero,mul_zero] at he
  exact emb_ne w.nonzero he.symm

theorem square_top (D : Deck 3 l h) :
    2 * form Fr 3 (D.level (residual j k) j) (D.level (residual j k) j) =
      emb (labelDelta k l h) := by
  have hh : D.level (fun z => residual j k z ^ 2) (3*k) =
      D.level (residual j k) j * D.level (residual j k) j := by
    rw [← w.boundary,two_mul]
    funext i
    rw [Deck.level,Deck.level,Pi.mul_apply,Deck.col_apply,Deck.col_apply,sq,
      layer_peak (w.residual_degree (D.mem i)) (w.residual_degree (D.mem i)),map_mul]
  rw [form_apply,← hh,D.contrast_level,← w.required_square,map_mul,map_ofNat]

end Missing
end StanleyM3.Pairing

