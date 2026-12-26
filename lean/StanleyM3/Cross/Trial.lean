module
public import StanleyM3.Cross.Variation

/-! A first new variation that still matches within the old pairs.
Reattachment gives the half-order bound before the mark is freed. -/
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

structure Trial (a m s c k w H J d e δ : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin m → RTree) (P : Fin m → List RTree) : Prop
    extends Reach a m s c k w H J d e δ l h u v x y W P where
  change : Change l h J δ
  matched_types : ∀ i,underneath J δ (x i) = underneath J δ (y i)

variable (p₀ : Trial a m s c k w H J d e δ l h u v x y W P)
include p₀

theorem Trial.extend (hz : z ∈ l+h) (hz' : z' ∈ l+h)
    (he : underneath J δ z=underneath J δ z') :
    SameThrough (lower z J) (lower z' J) δ := by
  apply (sameThrough_iff ((p₀.below_order hz).trans (p₀.below_order hz').symm)).mpr
  intro j hj hp
  rcases hj.eq_or_lt with rfl|ht
  · exact code_eq_iff.mpr ⟨iff_of_true (p₀.change.present _ hz) (p₀.change.present _ hz'),
      fun _ => he⟩
  have hv := p₀.change.prior _ hz _ hz'
  exact (sameThrough_iff hv.order).mp hv j (by omega) hp

theorem Trial.pair (i : Fin m) : SameThrough (lower (x i) J) (lower (y i) J) δ :=
  p₀.extend (p₀.left_mem i) (p₀.right_mem i) (p₀.matched_types i)

theorem Trial.actual (hz : z ∈ l+h) : Present z (J+δ) := by
  have he := (p₀.change.present z hz).spec
  exact ⟨route z J ++ route (lower z J) δ,lower (lower z J) δ,
    by rw [span_append,(p₀.present_J _ hz).spec.1,he.1],
    by rw [plug_append,he.2,(p₀.present_J _ hz).spec.2]⟩

theorem Trial.diag_less (i : Fin m) : orders x y i < a-J-δ := by
  let L := route (x i) J ++ route (lower (x i) J) δ
  have he : L = route (y i) J ++ route (lower (y i) J) δ := by
    unfold L
    rw [p₀.right_route,p₀.route_J,(p₀.pair i).route_eq le_rfl
      (p₀.lower_half.le.trans_eq (p₀.left_below i).symm)]
  have hx : plug L (lower (lower (x i) J) δ) = x i := by
    unfold L
    rw [plug_append,(p₀.change.present _ (p₀.left_mem i)).spec.2,
      (p₀.present_J _ (p₀.left_mem i)).spec.2]
  have hy : plug L (lower (lower (y i) J) δ) = y i := by
    rw [he,plug_append,(p₀.change.present _ (p₀.right_mem i)).spec.2,
      (p₀.present_J _ (p₀.right_mem i)).spec.2]
  have ho (z) (hz : z ∈ l+h) :=
    sub_order (p₀.change.present z hz) (p₀.below_order hz)
  by_contra! h
  have hh : lower (lower (x i) J) δ=lower (lower (y i) J) δ := by
    refine restore_segment L ((ho _ (p₀.left_mem i)).trans (ho _ (p₀.right_mem i)).symm) ?_
    rw [hx,hy,ho _ (p₀.left_mem i)]
    exact (p₀.diagonal_low i).mono h
  rw [hh,hy] at hx
  exact p₀.separate (p₀.paired.mem_left i) (p₀.paired.mem_right i) hx.symm

theorem Trial.next_half : 2*(J+δ)<a := by
  let i : Fin m := ⟨0,by have := p₀.three;omega⟩
  have := p₀.diag_less i
  have := p₀.limit i
  omega

theorem Trial.next_pair (i : Fin m) : SameThrough (x i) (y i) (J+δ) :=
  extend_known (p₀.next_half.le.trans_eq (p₀.left_order i).symm)
    (p₀.present_J _ (p₀.left_mem i)) (p₀.present_J _ (p₀.right_mem i))
    (p₀.same_J i) (p₀.pair i)

theorem Trial.precise (i : Fin m) :
    Agree (orders x y i) (slope (a-J-δ) (x i)) (slope (a-J-δ) (y i)) :=
  p₀.matched_prec i (p₀.pair i)

theorem Trial.zero_slope (hz : z ∈ l+h) : layer (slope (a-J-δ) z) 0=1 := by
  have hh := p₀.next_half
  have h₁ := p₀.distance
  have h₂ := indicator z (show 0<J+δ by omega) (hh.le.trans_eq (p₀.maximal z hz).symm)
  rw [p₀.maximal z hz,← Nat.sub_sub,ite_eq_left (p₀.actual hz)] at h₂
  rw [slope_zero (p₀.maximal z hz) (by omega) (by omega),h₂,Nat.cast_one]

end StanleyM3.Cross
