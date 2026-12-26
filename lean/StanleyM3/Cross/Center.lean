module
public import StanleyM3.Cross.SlopeTop
public import StanleyM3.Pairing.LeadingWeight

/-! Translate the slope polynomial by a common slope, and rescale the
remaining indeterminate to the first contact. The initial form is constant. -/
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

open Pairing (WeightAt shift scalar)

theorem Opening.slope_zero (g : Opening a m s c k w H l h u v x y) {z : RTree} (hz : z ∈ l+h) :
    layer (slope (a-k) z) 0 = 1 := by
  have h₁ := g.half
  have h₂ := g.positive
  rw [M3.slope_zero (g.maximal z hz) (by omega) (by omega),g.one hz,Nat.cast_one]

theorem Opening.grad_at (g : Opening a m s c k w H l h u v x y) (i : Fin m)
    {z : RTree} (hz : z ∈ l+h) :
    WeightAt (grad (x i) (a-k) z) H (gamma k H (x i) - gamma k H z) :=
  ⟨agree_sub.mpr (g.initial_column.agree _ (g.left_mem i) _ hz),
    g.slope_layer hz (g.left_mem i) g.hlt⟩

theorem Opening.same_gamma (g : Opening a m s c k w H l h u v x y) (i : Fin m) :
    gamma k H (y i) = gamma k H (x i) := by rw [gamma,gamma,g.paired.same]

theorem Opening.pair_slope (g : Opening a m s c k w H l h u v x y) (i : Fin m) :
    slope (a-k) (y i)-slope (a-k) (x i) = tag k (y i)-tag k (x i) := by
  rw [g.slope_sub (g.left_mem i) (g.right_mem i),g.paired.same,sub_self,add_zero]

theorem Opening.row_floor (g : Opening a m s c k w H l h u v x y) (i : Fin m) :
    (m-1)*H ≤ rowSum k x i := by
  calc
    _ = ∑ _j ∈ univ.erase i, H := by simp
    _ ≤ _ := sum_le_sum fun j hj => g.least _ _ (mem_erase.mp hj).1.symm

theorem Opening.weight_floor (g : Opening a m s c k w H l h u v x y) : m*H < w := by
  have hm := g.three
  let i : Fin m := ⟨0,by omega⟩
  have hv := g.row_min (g.paired.mem_left i) (g.paired.mem_right i) g.failure.prefix
  have hk := g.hlt
  have h₁ := g.row_floor i
  have h₂ := g.weights i
  have hh : (m-1)*H+H=m*H := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  omega

def shiftedProd {ι : Type} (H : ℕ) (U : ι → R) (S : Finset ι) : R[X] :=
  ∏ i ∈ S, (C (U i) + X*C (shift H))

def centeredSlope (a k : ℕ) (z : RTree) (x : Fin m → RTree) (i : Fin m) :=
  slope (a-k) (x i) - slope (a-k) z

def centeredDelta (a k H : ℕ) (z : RTree) (x y : Fin m → RTree) :=
  shiftedProd H (centeredSlope a k z x) univ - shiftedProd H (centeredSlope a k z y) univ

theorem center_apply (p₀ : Aligned k l h x y) (z : RTree) (A : R) :
    (centeredDelta a k H z x y).eval A =
    (Epoly a k l h).eval (A*shift H-slope (a-k) z) := by
  rw [centeredDelta,Epoly,eval_sub,eval_sub,Pairing.lin_eval,Pairing.lin_eval,
    Pairing.product,Pairing.product,← p₀.left,← p₀.right,Multiset.map_map,Multiset.map_map]
  simp only [shiftedProd,eval_prod,eval_add,eval_C,eval_mul,eval_X,centeredSlope,mul_one,
    show ∀ A B C : R, A-B+C=A+(C-B) by intros;ring]
  rfl

variable (z : Alternate a m s c k w H l h u v x y)
include z

theorem Alternate.eval_layer (i : Fin m) (A : R) (hA : layer A 0 = -1) (hn : n ≤ w) :
    layer ((Epoly a k l h).eval A) n = if n=w then rowLead k x y i else 0 := by
  by_cases he : n=w
  · subst n
    rw [ite_eq_left rfl,Pairing.leading_eval (fun j => (z.element i j).1)
      (B := -1) (by rw [hA];simp [layer])]
    rw [eval_eq_sum_range' (show (Epoly a k l h).natDegree < (Epoly a k l h).natDegree+2 by omega),
      Pairing.layer_sum,sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · rw [pow_one,mul_neg_one,layer,map_neg,coeff_neg]
      change -layer _ _ = _
      rw [(z.element i 1).2,ite_eq_left rfl,neg_neg]
    intro j _ hj
    have hv := (WeightAt.mk (z.element i j).1 rfl).mul (WeightAt.start ((-1:R)^j))
    rw [Nat.add_zero] at hv
    rw [hv.value,(z.element i j).2,ite_eq_right hj,zero_mul]
  rw [ite_eq_right he,eval_eq_sum_range,Pairing.layer_sum]
  exact sum_eq_zero fun j _ => layers_agree ((z.element i j).1.vanish_left _) (by omega)

theorem Alternate.focus (i : Fin m) (hn : n ≤ w) :
    Pairing.focus n (centeredDelta a k H (x i) x y) =
      C (if n=w then rowLead k x y i else 0) := by
  apply Pairing.scalar_ext
  intro t
  rw [Pairing.focus_eval _ _ (Pairing.pure_scalar t),center_apply z.paired,eval_C]
  apply z.eval_layer _ _ _ hn
  rw [layer_sub,Pairing.layer_zero_mul (Pairing.pure_scalar t),z.slope_zero (z.left_mem i),
    layer_pure_zero (Pairing.shift_pure H) z.hpos.ne, mul_zero,zero_sub]

end StanleyM3.Cross
