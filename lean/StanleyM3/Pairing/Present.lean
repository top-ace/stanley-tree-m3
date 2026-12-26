module
public import StanleyM3.Pairing.MiddleZero

/-! The present-position case of the pairing theorem. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ} {f g : RTree → R}

namespace Here
variable (w : Here a m s k j b t l h u)
include w

theorem three_zero (hm : m = 3) :
    deltaAt k l h (scaled (k-t) (upperLayer j t)) 2 = 0 := by
  subst m
  have hd := w.two_profile 0
  have hs := w.probe.sel_two_agree (by simpa using w.second_mixed)
  rw [mixedCoeff,coeff_sub,coeff_three _ w.lenL,coeff_three _ w.lenR,
    scalar,map_zero,add_zero,one_pow,one_mul] at hd
  simp only [layer,map_sub,coeff_sub,map_neg,coeff_neg] at hd
  rw [layer,layer] at hs
  rw [hs,sub_self] at hd
  exact hd.symm

theorem four_zero (hm : m = 4) :
    deltaAt k l h (scaled (k-t) (upperLayer j t)) 2 = 0 := by
  subst m
  let f := scaled (k-t) (newMark j t)
  let g := scaled (k-t) (upperLayer j t)
  have hs := w.probe.middle_agree (by simpa using w.second_mixed)
  have he : mixedCoeff l h (offset k 1) f 2 - mixedCoeff l h (offset k 0) f 2 =
      mixedCoeff l h (label k) f 2 - (middleTerm (label k) f l - middleTerm (label k) f h) := by
    simp only [mixedCoeff,coeff_sub]
    rw [sub_sub_sub_comm,coeff_four _ w.lenL,coeff_four _ w.lenR,sub_sub_sub_comm]
  have hh := congrArg (fun x => layer x (4*k)) he
  simp only [StanleyM3.Path.layer_sub] at hh
  unfold f at hh
  rw [w.two_profile,w.two_profile,w.probe.leading_mixed (by decide),hs,sub_self,sub_zero,
    scalar,scalar,map_zero,map_one,add_zero,one_pow,one_mul] at hh
  apply mul_left_cancel₀ (two_ne_zero : (2:R) ≠ 0)
  change (1+1:R)^2 * deltaAt k l h g 2 - deltaAt k l h g 2 = deltaAt k l h g 2 at hh
  change 2 * deltaAt k l h g 2 = _
  linear_combination hh

theorem impossible : False := by
  have h₃ := w.three
  have h₄ := w.few
  apply w.varies
  apply w.probe.rigid w.toUnmatched (w.delta_zero (by decide) (by omega))
  rcases show m = 3 ∨ m = 4 by omega with e|e
  · exact w.three_zero e
  exact w.four_zero e

end Here

/-- If the first failed position has a common present upper type,
the two multisets of labels agree. -/
theorem pairpresent (g : Gamma a m s k l h u) (ht : Table (l+h) a)
    (hx : x ∈ l+h) (hp : Present x k) : l.map (label k) = h.map (label k) := by
  by_contra he
  obtain ⟨j,b,t,w⟩ := (Unmatched.mk g he).defect ht
  exact Here.impossible ⟨w,fun y hy => (code_eq_iff.mp (g.common x hx y hy)).1.mp hp⟩

end StanleyM3.Pairing

