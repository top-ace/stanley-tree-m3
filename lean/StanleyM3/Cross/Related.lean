module
public import StanleyM3.Cross.Trunk

/-! Eliminate the original column between two interpolation estimates.
At later records the two contacts gained already exceed the segment
order. At the initial record use the stronger paired estimate. -/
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
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

theorem triangle_join {L B U : Fin m → R} (b t i : Fin m) :
    triangle B U b t i * (L t-L b) = triangle L U b t i * (B t-B b) -
      triangle L B b t i * (U t-U b) := by unfold triangle;ring

theorem drop_two (hh : Agree n (2 • F) 0) : Agree n F 0 := by
  apply Agree.cancel_smul (show 2 ≠ 0 by decide)
  rw [smul_zero];exact hh

theorem paired_minor (g : Opening a m s c k w H l h u v x y)
    (hr : Controlled a k r (H-e) x y) (hp : ∀ i,slope r (x i)=slope r (y i))
    (ht : t ≠ b) (hi : i ≠ b) (hi' : i ≠ t) :
    Agree (heights k x i b + heights k x i t + heights k x t b-(H-e))
      (triangle (top a k x) (col r x) b t i) 0 := by
  apply drop_two
  have hh := hr.minor g ht hi hi'
  convert hh using 1
  simp only [triangle,col,meanSlope,← hp,two_smul]
  ring

include q

theorem Record.join_minor (hr : Controlled a k r (H-e) x y)
    (hp : ∀ i,slope r (x i)=slope r (y i)) (h₀ : a-r ≤ J+e)
    (b i t : Fin m) :
    Agree (e+d) (triangle (col (a-J) x) (col r x) b t i) 0 := by
  rcases q.history with ⟨h₁,h₂⟩|⟨h₁,_⟩
  · rw [h₁,h₂] at h₀
    rw [h₂,Nat.sub_self] at hr
    rw [h₁]
    have he := PairedMark.exact_minor q.toOpening ⟨hr,hp⟩ h₀ b t i
    change triangle (col (a-k) x) (col r x) b t i=0 at he
    rw [he];exact Agree.refl _ _
  by_cases ht : t=b
  · subst t;simp [triangle,Agree.refl]
  by_cases hi : i=b
  · subst i;rw [(triangle_zero ..).1];exact Agree.refl _ _
  by_cases hi' : i=t
  · subst i;rw [(triangle_zero ..).2];exact Agree.refl _ _
  have hu := paired_minor q.toOpening hr hp ht hi hi'
  have hv := paired_minor q.toOpening q.paid q.slope_pair ht hi hi'
  have hs := (q.slope_contact ht).1
  have hs' := agree_sub.mpr (hr.bound t b ht)
  apply cancel_weight (q.top_contact ht)
  rw [triangle_join]
  have h₃ := (q.between hi).1
  have h₄ := (q.between hi').1
  have h₅ := (q.between ht).1
  have := q.reduced
  have h₆ := (hu.vanish_mul hs).sub (hv.vanish_mul hs')
  rw [sub_zero] at h₆
  exact h₆.mono (by omega)

theorem Record.next_formula (hh : Known l h J e) (b i : Fin m) :
    E (lower (x i) J) e = E (lower (x b) J) e+
      (layer (product (x b) J) e-layer (product (x i) J) e) := by
  apply sub_eq_iff_eq_add'.mp
  have he := hh _ (q.left_mem i) _ (q.left_mem b)
  have h₀ : 2*e < (lower (x i) J).order := by
    rw [q.left_below]
    have := q.triple;have := q.half_J
    have hm := q.three
    have hl := Nat.mul_le_mul_right (J+(H-e)) (show 2 ≤ m-1 by omega)
    have := q.room_J;have := q.aw;have := q.endpoint;have := q.height;have := q.width
    omega
  have hv := (he.mono (Nat.sub_le e 1)).first_eq q.positive_e h₀
    (q.below_common (q.left_mem i) (q.left_mem b))
  rw [q.below_head (q.left_mem i) (q.left_mem b),
    extra_eq ((sameThrough_iff he.order).mp he e le_rfl q.positive_e),sub_self,add_zero] at hv
  exact hv

end StanleyM3.Cross
