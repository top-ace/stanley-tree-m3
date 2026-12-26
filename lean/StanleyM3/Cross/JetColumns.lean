module
public import StanleyM3.Cross.TopProduct

/-! The two products have identical ordinary columns after centering. -/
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

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


variable {f : Fin m → RTree} {W Z : Fin m → R} {z : RTree}

theorem anchored_action (ho : z.order=a) (hr : k<r) :
    Action a (a-k) (relative a r z) :=
  (Action.atom ..).sub ((Action.atom ..).mul (fixed_slope ho hr).1 (fixed_slope ho hr).2)

theorem relative_zero (hh : k < r) (ho : z.order=a) (u : RTree) :
    relative a (a-k) u (slope r z)=0 := by
  rw [relative_apply,(fixed_slope ho hh).1,(fixed_slope ho hh).2,mul_zero,sub_zero]

theorem columns_fixed (hk : k < j) (hj : 2*j<a) (ho : z.order=a)
    (hf : ∀ i,(f i).order=a)
    (hv : ∀ i, slope (a-k) (f i)-slope (a-k) z=W i)
    (hw : ∀ i, slope (a-j) (f i)-slope (a-j) z=Z i) :
    Columns a (a-k) (relative a (a-k) z) (relative a (a-j) z) f W Z := by
  refine ⟨anchored_action ho (by omega),anchored_action ho (by omega),
    hf,fun i => (relative_row (hf i) _ _).trans (hv i),
    fun i => (relative_row (hf i) _ _).trans (hw i),?_,?_,?_⟩
  · intro i
    rw [← hv,map_sub,relative_zero (by omega) (hf i),relative_zero (by omega) ho,sub_zero]
  · intro i
    rw [← hw,map_sub,relative_zero (by omega) (hf i),relative_zero (by omega) ho,sub_zero]
  intro i
  rw [← hw,map_sub,relative_zero (by omega) (hf i),relative_zero (by omega) ho,sub_zero]

include q

theorem Edge.left_col (b : Fin m) :
    Columns a (a-k) (relative a (a-k) (x b)) (relative a (a-j) (x b))
      x (L a k x b) (V a j x b) :=
  columns_fixed q.later q.half_j (q.left_order b) q.left_order (fun _ => rfl) (fun _ => rfl)

theorem Edge.right_col (b : Fin m) :
    Columns a (a-k) (relative a (a-k) (x b)) (relative a (a-j) (x b))
      y (L a k x b) (V' a j x y b) :=
  columns_fixed q.later q.half_j (q.left_order b) q.right_order
    (fun i => by rw [q.paired_slope];rfl) (fun _ => rfl)

theorem Edge.product_one (b : Fin m) :
    jetTop1 a k j x b (core l h) = (m-2).factorial *
      ∑ i,(norm1 (univ.erase i) (L a k x b) (V a j x b) -
        norm1 (univ.erase i) (L a k x b) (V' a j x y b)) := by
  rw [jetTop1,core,map_sub,map_sub,map_sub,(q.left_col b).one q.three q.paired.left,
    (q.right_col b).one q.three q.paired.right,← mul_sub,sum_sub_distrib]

theorem Edge.product_two (b : Fin m) :
    jetTop2 a k j x b (core l h) = (m-3).factorial *
      ∑ i,(norm2 (univ.erase i) (L a k x b) (V a j x b) -
        norm2 (univ.erase i) (L a k x b) (V' a j x y b)) := by
  rw [jetTop2,core,map_sub,map_sub,map_sub,map_sub,(q.left_col b).two q.three q.paired.left,
    (q.right_col b).two q.three q.paired.right,← mul_sub,sum_sub_distrib]

end StanleyM3.Cross
