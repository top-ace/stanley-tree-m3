module
public import StanleyM3.Cross.TagWeights

/-! No early variation below the cut. The three possible polygon sizes
contradict the primitive labels of actual rooted tree profiles. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Moments (alpha Quadratic)

theorem Axes.three {D G : Fin m → R} (p₀ : Axes j k H x y D G)
    (hm : m=3) (he : ∑ i,D i=0) : False := by
  subst m
  rw [Fin.sum_univ_three] at he
  exact p₀.no_triple le_rfl 0 1 2 (.inr (by linear_combination he))

theorem Axes.no_conic {D G : Fin m → R} (p₀ : Axes j k H x y D G)
    {Q : FieldR[X]} {c : FieldR}
    (hq : Quadratic (liftR ∘ G) Q) (he : ∀ i,liftR (D i)=c*alpha (liftR ∘ G) i) :
    False := by
  have hm := hq.size
  let i : Fin m := ⟨0,by omega⟩
  rcases (Moments.polygon_pure ℕ hq).2 with h|h|h
  · apply p₀.three h
    apply lift_inj
    rw [map_sum,map_zero]
    simp_rw [he,← mul_sum]
    have hs := Moments.weighted_power hq.inj (show 0 < m by omega)
    rw [ite_eq_right (by omega)] at hs
    simp only [pow_zero,mul_one] at hs
    rw [hs,mul_zero]
  · obtain ⟨t,u,ht,hu,h₁,h₂⟩ := four_base hq h i
    apply p₀.no_square hm ht hu
    · apply lift_inj
      rw [map_neg,he,he,h₁,mul_neg]
    apply lift_inj
    simp only [map_add,map_mul,map_sub,map_zero,he]
    simp only [Function.comp_apply] at h₂
    linear_combination c*h₂
  obtain ⟨t,u,h₁⟩ := six_base hq h i
  apply p₀.no_triple hm t u i
  left
  apply lift_inj
  rw [map_add,he,he,he,← mul_add,h₁]

theorem Alternate.early (g : Alternate a m s c k w H l h u v x y) : Known l h k H := by
  by_contra he
  obtain ⟨j,hj,hc⟩ := g.next he
  obtain ⟨d,W,P,f⟩ := g.frames
  let b : Fin m := ⟨0,by have := g.three;omega⟩
  obtain ⟨c,Q,_,hq,hr⟩ := g.tag_conic b
  exact ((two_axes g f hc hj).reflect (gamma k H (x b)) (layer_pure ..)).no_conic hq hr

end StanleyM3.Cross
