module
public import StanleyM3.Disjoint.MarkDegrees

/-! If the leading genuine-root product has increment degree at least m,
the leading monic difference is independent of the root variable.
The first layer of the full difference is recovered before evaluation. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open HighCol (At factors scaled cross)
variable {a m n j s c k w : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {S : Finset ℕ} {d : ℕ → ℕ} {F G : R}

abbrev entries (S : Finset ℕ) := scaled (free S)
abbrev array (S : Finset ℕ) (h : Multiset RTree) (x : RTree) := cross (entries S) h x

theorem at_root (q : Pair a m s l h u v) (S : Finset ℕ) (hx : x ∈ l) :
    (transformed a l h u v (free S)).eval (-entries S x) = array S h x * (-free S (forest v)) := by
  rw [HighCol.transformed_difference q]
  exact HighCol.difference_eval hx _ _ _ _

theorem root_constant (S : Finset ℕ) (x : RTree) :
    layer ((-entries S x).coeff 0) 0 = -1 := by
  rw [entries,scaled,coeff_neg,show ∀ F, layer (-F) 0 = -layer F 0 by simp [layer],
    (free_graded S).comm,tail_prefix (x:=x) rfl _ x.order_pos,P_zero,map_one,coeff_one,ite_eq_left rfl]

theorem root_precision (q : Pair a m s l h u v) (hx : x ∈ l)
    (hd : X^w ∣ array S h x) : ∀ i, X^w ∣ (transformed a l h u v (free S)).coeff i := by
  apply q.eval_dvd (free_graded S) (z := -entries S x)
    ((root_constant S x).trans_ne (neg_ne_zero.mpr one_ne_zero))
  rw [at_root q S hx]
  exact dvd_mul_of_dvd_left hd _

theorem root_coeff (q : Pair a m s l h u v) (hx : x ∈ l) (hd : X^w ∣ array S h x) :
    (stage (transformed a l h u v (free S)) w).eval ((-entries S x).coeff 0) =
      -(array S h x).coeff w * (free S (forest v)).coeff 0 := by
  rw [stage_eval_at _ _ _ (root_precision q hx hd),at_root q S hx,edge _ _ hd,coeff_neg]
  ring

theorem root_lift (q : Alpha a m s c k l h u v) (hx : x ∈ l) (hh : Tall a S d)
    (hd : X^w ∣ array S h x) (hg : High d m ((array S h x).coeff w)) :
    Leading a l h u v S w := by
  apply filtered q hh (root_precision q.toPair hx hd) (root_constant S x)
  rw [root_coeff q.toPair hx hd,High,map_mul,map_neg]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr hg) _

namespace Leading
variable (p : Leading a l h u v S w)
include p

theorem stage_constant :
    stage (Main S l h) w = C (((Main S l h).coeff 0).coeff w) := by
  ext i : 2
  rw [stage_coeff,coeff_C]
  split
  · subst i; rfl
  · rename_i hi
    exact X_pow_dvd_iff.mp (p.positive _ (Nat.pos_of_ne_zero hi)) _ (Nat.lt_succ_self _)

theorem full_constant (q : Pair a m s l h u v) :
    stage (transformed a l h u v (free S)) w = C ((free S (delta l h u v)).coeff w) := by
  let D := transformed a l h u v (free S)
  have he : stage D w = C ((D.coeff 0).coeff w) := by
    ext i : 2
    rw [stage_coeff,coeff_C]
    split
    · subst i; rfl
    · rename_i hi
      have hz := X_pow_dvd_iff.mp (p.positive _ (Nat.pos_of_ne_zero hi)) w (Nat.lt_succ_self _)
      rw [show D = transformed _ _ _ _ _ _ from rfl,transformed_coeff,
        remove_minor_at q (free_graded S) p.full p.small]
      exact mul_eq_zero_of_left hz _
  have hs := stage_eval_at D w (free S (StanleyM3.p a)) p.full
  rw [he,eval_C] at hs
  unfold D transformed at hs
  rw [cost_full] at hs
  exact he.trans (congrArg C hs)

theorem full_low : X^w ∣ free S (delta l h u v) := by
  rw [← cost_full (free S) a]
  exact dvd_eval p.full _

theorem full_value (q : Pair a m s l h u v) (hx : x ∈ l) (hd : X^w ∣ array S h x) :
    (free S (delta l h u v)).coeff w =
      -(array S h x).coeff w * (free S (forest v)).coeff 0 := by
  rw [← root_coeff q hx hd,p.full_constant q,eval_C]

theorem eval_monic (A : R[X]) :
    ((Main S l h).eval A).coeff w = ((Main S l h).coeff 0).coeff w := by
  rw [← stage_eval_at (Main S l h) _ _ p.monic,p.stage_constant,eval_C]

end Leading
end StanleyM3.Disjoint
