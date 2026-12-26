module
public import StanleyM3.Pairing.ResidualPlane

/-! At the endpoint every residual layer strictly before j is
affine. Completion therefore changes the top by an affine vector. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t : ℕ}

namespace Missing
variable (w : Missing a s k j b t k l h u) (D : Deck 3 l h)
include w

theorem residual_contrast (i : ℕ) : contrast Fr 3 (D.level (residual j k) i) = 0 := by
  have he : bracket l h (residual j k) = 0 := by
    rw [← w.paid_sum]
    apply bracket_congr
    intro z _
    rw [paidMark,scaled,Nat.sub_self,shift,pow_zero,one_mul]
  rw [D.contrast_level,he,(WeightAt.zero _).value,map_zero]

theorem residual_orthogonal (i : ℕ) :
    form Fr 3 (D.col (label k)) (D.level (residual j k) i) = 0 := by
  by_cases hi : i < k
  · rw [D.level_low (fun z _ => (residual_lead z j k).low) hi,map_zero]
  by_cases hu : j < i
  · rw [D.level_above (fun _ hz => w.residual_degree hz) hu,map_zero]
  rw [D.level_residual (not_lt.mp hi)]
  exact w.E_perp D (by have := w.width3;have := w.later;omega)

theorem residual_square (hi : i < 2*j) :
    contrast Fr 3 (D.level (fun z => residual j k z ^ 2) i) = 0 := by
  rw [w.boundary] at hi
  have hv := D.contrast_zero w.paid_square hi
  simpa only [paidMark,scaled,Nat.sub_self,shift,pow_zero,one_mul] using hv

theorem residual_line (hi : i < j) :
    D.level (residual j k) i ∈ affineLine (D.col (label k)) := by
  have ha := w.narrow
  have hj := w.width3
  have hk := w.later
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hlo := fun r (hr : r < i) => ih r hr (hr.trans hi)
    have hs := fun r (hr : r < 2*j) => w.residual_square D hr
    have hv := Unmatched.residual_self D (w.residual_contrast D)
      (w.residual_orthogonal D) hs hlo hi
    apply w.orth_after D (w.residual_contrast D) (w.residual_orthogonal D i) hv
    · intro hn r hr _
      by_cases hu : j < r
      · rw [D.level_above (fun _ hz => w.residual_degree hz) hu]
        exact Submodule.zero_mem _
      exact w.residual_plane D (w.residual_contrast D) (w.residual_orthogonal D) hs hlo
        hi hr (not_lt.mp hu) hn
    · intro r hr d hd
      by_cases he : r < k
      · rw [D.level_low (fun z _ => (residual_lead z j k).low) he,map_zero,
          LinearMap.zero_apply]
      exact orth_line (D.contrast_zero w.inverse_sum (by omega))
        (D.label_zero w.inverse_theta (by omega)) (hlo r hr)
    intro r hr
    exact D.contrast_zero w.residual_inverse (by omega)

theorem early_E (hi : i < j) :
    D.level (markedAt j) i ∈ affineLine (D.col (label k)) := by
  rcases lt_or_ge i k with hu|hu
  · obtain ⟨c,hc⟩ := w.E_common D hu
    rw [hc]
    exact Submodule.smul_mem _ _ (base_line _)
  rw [← D.level_residual hu]
  exact w.residual_line D hi

theorem completion_affine :
    D.level (residual j k) j - D.col (label j) ∈ affineLine (D.col (label k)) := by
  rw [D.level_residual w.later.le,D.level_E w.toPair (by have := w.half;omega),
    add_sub_cancel_left]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (w.early_E D (mem_range.mp hi))

theorem square_transfer :
    form Fr 3 (D.level (residual j k) j) (D.level (residual j k) j) =
      form Fr 3 (D.col (label j)) (D.col (label j)) := by
  have hj := w.width3
  have hk := w.later
  have h₁ := orth_line (w.residual_contrast D j) (w.residual_orthogonal D j)
    (w.completion_affine D)
  have h₂ := orth_line (w.label_sum_zero D (i := j) (by omega))
    (w.label_form_zero D (by omega)) (w.completion_affine D)
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,form_symm (D.col (label j))] at h₁
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at h₂
  exact h₁.trans h₂

end Missing
end StanleyM3.Pairing

