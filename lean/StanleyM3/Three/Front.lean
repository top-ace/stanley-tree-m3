module
public import StanleyM3.Three.Dividing

/-! At the first product order strip the smallest power of the new
mark. The remaining coefficients retain the original restrictions
on weight and on the number of available factors. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open Finset

def root (S : Finset ℕ) (x : RTree) := (-entries S x).coeff 0
def minor (S : Finset ℕ) (u : Multiset RTree) := (free S (forest u)).coeff 0

structure Front (q : Alpha a 3 s c k l h u v) (r z : ℕ) (S : Finset ℕ)
    (x : RTree) (w t : ℕ) (G : R) : Prop extends Band a r z S where
  left : x ∈ l
  positive : 0 < w
  power : 2 ≤ t
  small : u ≠ v → s < z ∧ s < 2*r
  start : HighCol.At (array S h x) w (-(p r ^ t * G))

namespace Front
variable (P : Front q r z S x w t G)
include P

theorem precision :
    ∀ i, X^w ∣ (transformed a l h u v (free S)).coeff i :=
  root_precision q.toPair P.left P.start.dvd

theorem full_low : X^w ∣ free S (delta l h u v) := by
  rw [← cost_full (free S) a]
  exact dvd_eval P.precision _

theorem small_equal : minor S u = minor S v := by
  have h := X_pow_dvd_iff.mp (P.precision 3) _ P.positive
  rwa [transformed_coeff,q.col_top,map_sub,coeff_sub,sub_eq_zero] at h

theorem at_root :
    (stage (transformed a l h u v (free S)) w).eval (root S x) =
      p r ^ t * G * minor S u := by
  rw [root,root_coeff q.toPair P.left P.start.dvd,P.start.coeff,neg_neg,P.small_equal]
  rfl

theorem high_full (i : ℕ) :
    High (Disjoint.indicator r) t ((free S (col a l h u v i)).coeff w) := by
  apply high_columns q.toPair (free_graded S) (root_constant S x)
  change High _ _ ((stage _ _).eval (root S x))
  rw [P.at_root,mul_assoc]
  exact high_power ..

theorem minor_vanish : (free S (forest u-forest v)).coeff w = 0 := by
  have hs := P.high_full 3
  rw [q.col_top] at hs
  exact (P.toBand.minor q P.small w).zero hs P.power

theorem full_column (i : ℕ) :
    (free S (col a l h u v i)).coeff w = ((Main S l h).coeff i).coeff w * minor S u :=
  remove_minor_at q.toPair (free_graded S) P.precision P.minor_vanish i

theorem high_main (i : ℕ) :
    High (Disjoint.indicator r) t (((Main S l h).coeff i).coeff w) := by
  have hh := P.high_full i
  rw [P.full_column,High,map_mul] at hh
  exact cancel_cost (graded_unit (free_graded S) _ _) hh

theorem main_eval :
    (stage (Main S l h) w).eval (root S x) = p r ^ t * G := by
  have he : stage (transformed a l h u v (free S)) w =
      stage (Main S l h) w * C (minor S u) := by
    ext i : 2
    rw [stage_coeff,transformed_coeff,P.full_column,coeff_mul_C,stage_coeff]
  have hh := P.at_root
  rw [he,eval_mul,eval_C] at hh
  exact mul_right_cancel₀ (HighCol.small_unit (free_graded S) u) hh

omit P in
theorem main_direct (q : Alpha a 3 s c k l h u v) (i : ℕ) :
    ((Main S l h).coeff i).coeff w =
      (free S ((mark a (M3.core l h)).coeff i)).coeff w := by
  have he : (mark a (M3.core l h)).map (free S).toRingHom = Main S l h := by
    rw [M3.core,map_sub,Polynomial.map_sub,HighCol.factor_image _ q.left,
      HighCol.factor_image _ q.right]
    rfl
  rw [← he,coeff_map];rfl

end Front
end StanleyM3.Three

