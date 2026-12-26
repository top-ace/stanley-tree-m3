module
public import StanleyM3.Cross.Response

/-! Common leading ratio of the accelerating column. -/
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

def L (a k : ℕ) (x : Fin m → RTree) (b i : Fin m) := top a k x i-top a k x b
def V (a j : ℕ) (x : Fin m → RTree) (b i : Fin m) := slope (a-j) (x i)-slope (a-j) (x b)
def V' (a j : ℕ) (x y : Fin m → RTree) (b i : Fin m) := slope (a-j) (y i)-slope (a-j) (x b)

theorem weights_two (hh : Agree n (2*F) 0) : Agree n F 0 := by
  apply drop_two
  rwa [two_smul,← two_mul]

include q

theorem Edge.precise_aux (i : Fin m) : Agree j (slope (a-j) (x i)) (slope (a-j) (y i)) :=
  (q.move.pairs i).mono (q.long i)

theorem Edge.V_traces (i b : Fin m) :
    Agree H (L a k x b i) 0 ∧ Agree (H-g) (V a j x b i) 0 ∧
    Agree (H-g) (V' a j x y b i) 0 := by
  have hv : Agree (H-g) (V a j x b i) 0 := by
    by_cases hi : i=b
    · rw [hi,V,sub_self];exact Agree.refl _ _
    exact (q.next_start hi).1
  refine ⟨?_,hv,?_⟩
  · by_cases hi : i=b
    · rw [hi,L,sub_self];exact Agree.refl _ _
    exact (q.top_start hi).1
  have he := (q.precise_aux i)
  exact (((he.symm.mono (show H-g ≤ j by have := q.hlt;have := q.later;omega)).sub
    (Agree.refl _ (slope (a-j) (x b))))).trans hv

theorem Edge.mean_minor (ht : t ≠ b) (i : Fin m) :
    Agree (3*H-g) (triangle (top a k x) (meanSlope (a-j) x y) b t i) 0 := by
  by_cases hi : i=b
  · rw [hi,(triangle_zero ..).1];exact Agree.refl _ _
  by_cases hi' : i=t
  · rw [hi',(triangle_zero ..).2];exact Agree.refl _ _
  have he := q.move.minor q.toOpening ht hi hi'
  rwa [q.common_height ht,q.common_height hi,q.common_height hi',
    show H+H+H=3*H by omega] at he

theorem Edge.V_ratio (ht : t ≠ b) (i : Fin m) :
    Agree (min (3*H-g) (j+H)) (V a j x b i*L a k x b t) (V a j x b t*L a k x b i) := by
  have hv (u) : Agree j (shiftDelta a j x y u) 0 := (Pairing.weight_pure (q.shift_pure u)).low
  have hh (u v : Fin m) : Agree (j+H)
      ((shiftDelta a j x y u-shiftDelta a j x y b)*L a k x b v) 0 :=
    (show Agree j (shiftDelta a j x y u-shiftDelta a j x y b) 0 by
      simpa using (hv u).sub (hv b)).vanish_mul (q.V_traces v b).1
  have hs := (hh i t).sub (hh t i)
  rw [sub_zero] at hs
  have he := (q.mean_minor ht i).mono (min_le_left _ (j+H))
  rw [← agree_sub]
  apply weights_two
  convert he.vanish_add (hs.mono (min_le_right _ _)) using 1
  unfold triangle meanSlope shiftDelta V L
  ring

theorem Edge.V'_ratio (ht : t ≠ b) (i : Fin m) :
    Agree (min (3*H-g) (j+H)) (V' a j x y b i*L a k x b t) (V a j x b t*L a k x b i) := by
  apply Agree.trans _ (q.V_ratio ht i)
  apply Agree.mono (trans_product (n:=j) (d:=H) _ (q.V_traces t b).1) (min_le_right _ _)
  exact (q.precise_aux i).symm.sub (Agree.refl _ _)

theorem Edge.cross_value (ht : t ≠ b) (i : Fin m) :
    layer (L a k x b t) H * layer (V' a j x y b i) (H-g) =
      layer (V a j x b t) (H-g)*layer (L a k x b i) H := by
  have hk := q.hlt
  have hl := q.later
  have hp := q.hpos
  have hg := q.reduce
  have he := (q.V'_ratio ht i) (H-g+H) (by omega)
  rw [leading_product (q.V_traces i b).2.2 (q.V_traces t b).1,
    leading_product (q.V_traces t b).2.1 (q.V_traces i b).1] at he
  rw [mul_comm];exact he

end StanleyM3.Cross
