module
public import StanleyM3.Pairing.MissingBlocks

/-! Undo the zero-cost substitution for the three quadratic entries.
The order of the two partial derivatives is immaterial. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_comm)
variable {t : ℕ}

def twice (i j k : ℕ) (l h : Multiset RTree) :=
  layer (pderiv i (pderiv j (bigDelta l h))) (3*k)

theorem paid_zero (a j : ℕ) (F : R) : paid a j 0 F = pderiv (a-j) F - pderiv a F := by
  rw [paid,ite_eq_left rfl,LinearMap.sub_apply,LinearMap.smul_apply,shift,pow_zero,
    one_smul,part_apply,part_apply]

theorem block_10 (a k j : ℕ) (l h : Multiset RTree) :
    block a 3 k j 0 0 l h 2 1 0 =
      2*(twice a (a-j) k l h - twice a a k l h) := by
  norm_num [block,polar,mixedPart,Nat.choose,paid_zero,part_apply,
    StanleyM3.Path.layer_sub,twice]

theorem block_11 (a k j : ℕ) (l h : Multiset RTree) :
    block a 3 k j 0 0 l h 2 1 1 =
      2*(twice (a-k) (a-j) k l h - twice (a-k) a k l h) := by
  norm_num [block,polar,mixedPart,Nat.choose,paid_zero,part_apply,
    StanleyM3.Path.layer_sub,twice]

theorem block_20 (a k j : ℕ) (l h : Multiset RTree) :
    block a 3 k j 0 0 l h 2 2 0 =
      twice (a-j) (a-j) k l h - block a 3 k j 0 0 l h 2 1 0 - twice a a k l h := by
  rw [block_10]
  norm_num [block,polar,mixedPart,Nat.choose,sq,mul_apply_eq_comp,paid_zero,
    StanleyM3.Path.layer_sub,twice]
  rw [pderiv_comm (a-j) a]
  ring

theorem Gamma.twice_top (g : Gamma a 3 s k l h u) :
    twice a a k l h = 2*labelDelta k l h := by
  have he := panel_factor (f := fun _ => 1) g.toPair g.basic.top
    (fun z hz => top_deriv (g.maximal z hz)) (3*k) 2
  rw [T,panel_constant g.toPair,one_pow,one_mul,g.orth_first.value] at he
  norm_num [Nat.factorial,sq,mul_apply_eq_comp,part_apply] at he
  exact he

namespace Missing
variable (w : Missing a s k j b t k l h u)
include w

theorem twice_k : twice (a-k) a k l h = -3*labelDelta k l h := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have he := (w.absent_entries hx' (w.absent _ hx')).2
  rw [pair_one,signedTop] at he
  norm_num [Nat.factorial,Nat.choose,nsmul_eq_mul,pd_succ] at he
  rw [twice,pderiv_comm]
  apply mul_left_cancel₀ (two_ne_zero : (2:R) ≠ 0)
  linear_combination he

theorem twice_forbidden (hr : 2*k ≤ j+s) :
    twice (a-k) (a-j) k l h = 0 ∧ twice (a-j) (a-j) k l h = 0 := by
  have ha := w.half
  have hk := w.later
  have ht (i : ℕ) (hi : k ≤ i) (hu : i ≤ j) : twice (a-i) (a-j) k l h = 0 := by
    have he := ((agree_sub.mpr w.original).pd (a-j)).pd (a-i)
    rw [map_zero,map_zero] at he
    exact layers_agree he (by omega)
  exact ⟨ht k le_rfl hk.le,ht j hk.le le_rfl⟩

theorem raw_forbidden :
    twice (a-k) (a-j) k l h = 0 ∧ twice (a-j) (a-j) k l h = 0 :=
  w.twice_forbidden (by have := w.earlier_room;omega)

end Missing
end StanleyM3.Pairing

