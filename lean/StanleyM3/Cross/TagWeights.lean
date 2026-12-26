module
public import StanleyM3.Cross.Turn

/-! Constant layers of the scaled moments identify the actual paired
label differences with a common multiple of the nodal weights. -/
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

theorem Axes.reflect {D G : Fin m → R} (p₀ : Axes j k H x y D G) (c : R) (hc : Pure H c) :
    Axes j k H x y D (fun i => c-G i) := by
  refine ⟨p₀.left,p₀.right,p₀.varies,fun i => pure_difference hc (p₀.gpure i),
    p₀.dpure,p₀.dnonzero,fun i j e => p₀.distinct (sub_right_injective e),p₀.diff,?_⟩
  intro b i t
  rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left]
  linear_combination -p₀.sums b i t

def Tpoint (k : ℕ) (x : Fin m → RTree) (b : Fin m) (z : RTree) := tag k (x b) - tag k z

variable (g : Alternate a m s c k w H l h u v x y)
include g

theorem Alternate.tag_moment (b : Fin m) (hn : j+n<m) :
    ∑ i, ((Tpoint k x b (x i))^n - (Tpoint k x b (y i))^n)*points k H x b i^j = 0 := by
  have hh := g.balanced b g.initial_column (fun _ => rfl) n 0
  simp only [pow_zero,mul_one,zero_mul,add_zero] at hh
  have hs := layers_agree (hh j hn) (show n*k+j*H < _ by have := g.hlt;omega)
  rw [Pairing.layer_sum] at hs
  refine Eq.trans (sum_congr rfl ?_) hs
  intro i _
  exact (((weight_pow (weight_center g.toOpening b (g.left_mem i)) n).sub
    (weight_pow (weight_center g.toOpening b (g.right_mem i)) n)).mul
      (weight_pow (g.nodes_at b i) j)).value.symm

theorem Alternate.lifted_moment (b : Fin m) (hn : j+n<m) :
    ∑ i, ((liftR (Tpoint k x b (x i)))^n - (liftR (Tpoint k x b (y i)))^n)*
      (liftR (points k H x b i))^j = 0 := by
  simpa only [map_sum,map_mul,map_sub,map_pow,map_zero] using congrArg liftR (g.tag_moment b hn)

theorem Alternate.tag_conic (b : Fin m) :
    ∃ (c : FieldR) (Q : FieldR[X]), c ≠ 0 ∧
      Quadratic (liftR ∘ points k H x b) Q ∧
      ∀ i,liftR (jump k x y i) = c*alpha (liftR ∘ points k H x b) i := by
  have hm := g.three
  have hb := lift_inj.comp (g.points_injective b)
  obtain ⟨c,hc,hd⟩ := barycentric (D:=fun i => liftR (jump k x y i)) hb
    (fun i => lift_ne (sub_ne_zero.mpr (g.different i))) (by omega) (by
      intro j hj
      simpa only [map_sum,map_mul,map_pow,map_zero,Function.comp_apply] using congrArg liftR
        (jump_moment g.toOpening b hj))
  have he (i) : liftR (Tpoint k x b (x i))-liftR (Tpoint k x b (y i)) =
      c*alpha (liftR ∘ points k H x b) i := by
    rw [← map_sub,Tpoint,Tpoint,sub_sub_sub_cancel_left]
    exact hd _
  obtain ⟨Q,hQ⟩ := conic (b:=liftR ∘ points k H x b)
    (L:=fun i => liftR (Tpoint k x b (x i))) (U:=fun i => liftR (Tpoint k x b (y i)))
    hm hb hc he (fun j hj => g.lifted_moment b hj) (fun j hj => g.lifted_moment b hj)
  exact ⟨c,Q,hc,hQ,hd⟩

end StanleyM3.Cross
