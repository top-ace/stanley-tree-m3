module
public import StanleyM3.Three.Front

/-! A quadratic polynomial in the root variable after removing the
lowest power of the new mark. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open Finset

def coreCol (a : ℕ) (l h : Multiset RTree) (i : ℕ) :=
  (mark a (M3.core l h)).coeff i

structure Stripped (q : Alpha a 3 s c k l h u v) (r z : ℕ) (S : Finset ℕ)
    (x : RTree) (w t : ℕ) (G : R) (N : ℕ → R) : Prop extends Front q r z S x w t G where
  column : ∀ i, ((Main S l h).coeff i).coeff w = p r ^ t * N i

theorem Front.strip (P : Front q r z S x w t G) :
    ∃ N, Stripped q r z S x w t G N := by
  choose N hN using fun i => factor_high (P.high_main i)
  exact ⟨N,P,hN⟩

theorem main_degree (q : Alpha a 3 s c k l h u v) (w : ℕ) (S : Finset ℕ) :
    (stage (Main S l h) w).natDegree < 4 := by
  have hd : (Main S l h).natDegree ≤ 3 :=
    (natDegree_sub_le ..).trans (max_le ((degree_factors ..).trans_eq q.lenL)
      ((degree_factors ..).trans_eq q.lenR))
  apply Nat.lt_succ_of_le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [stage_coeff,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),coeff_zero]

namespace Stripped
variable (P : Stripped q r z S x w t G N)
include P

theorem core (i : ℕ) :
    (free S (coreCol a l h i)).coeff w = p r ^ t * N i := by
  rw [coreCol,← Front.main_direct q,P.column]

theorem whole (i : ℕ) :
    (free S (col a l h u v i)).coeff w = p r ^ t * (N i*minor S u) := by
  rw [P.full_column,P.column,mul_assoc]

theorem bound (i : ℕ) : Thin (charge r z) (2*(3-i)-t) (N i) := by
  have he := P.columns q.toPair i w
  rw [P.column] at he
  have hh := thin_extract he
  rwa [P.mark_price,mul_one] at hh

theorem weight (hi : 2*(3-i) < t) : N i = 0 := by
  have he := P.columns q.toPair i w
  rw [P.column] at he
  have hh : High (charge r z) t (p r ^ t * N i) := by
    rw [High,map_mul,map_pow,cost_p,P.mark_price,pow_one,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  exact (mul_eq_zero.mp (he.zero hh hi)).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero _))

theorem equation : N 0 + N 1 * root S x + N 2 * (root S x)^2 = G := by
  have he := P.main_eval
  rw [eval_eq_sum_range' (main_degree q w S)] at he
  simp only [sum_range_succ,sum_range_zero,stage_coeff,P.column,
    P.weight (show 2*(3-3)<t by have := P.power;omega),mul_zero,zero_mul,add_zero,zero_add,
    pow_zero,pow_one,mul_one] at he
  apply mul_left_cancel₀ (pow_ne_zero t (MvPolynomial.X_ne_zero r : p r ≠ 0))
  rw [← he]
  ring

end Stripped
end StanleyM3.Three

