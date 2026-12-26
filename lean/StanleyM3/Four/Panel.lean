module
public import StanleyM3.Four.Factors

/-! Remove the first surviving power of the new variable before
performing the root substitution. Four branches allow up to two
further root or auxiliary positions after this division. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Four
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint StanleyM3.Three

variable {a s c k i j n d b r z t e w : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a 4 s c k l h u v} {P : Record q} {strong : Bool}
variable {A B F G : R} {N : ℕ → R}

open MvPolynomial (pderiv)

structure Panel (P : Record q) (strong : Bool) (e r z : ℕ)
    (x : RTree) (w t : ℕ) (G : R) (N : ℕ → R) : Prop extends Scene P strong e r z where
  left : x ∈ l
  power : 3 ≤ t
  front : HighCol.At (array (marks a r) h x) w (-(p r ^ t * G))
  column : ∀ i, (free (marks a r) (col a l h u v i)).coeff w = p r ^ t * N i

namespace Scene
variable (H : Scene P strong e r z)
include H

theorem minor_one {L : Multiset RTree} (hs : total L = s) :
    (free (marks a r) (forest L)).coeff 0 = 1 := by
  rw [free,← ray_one,ray_const (pay_zero _ _ _),eval_C,base_coeff,(forest_bound L).2,map_one]
  intro i hi
  have hv := H.small.trans_le (H.band.bounded _ hi).1
  rw [Connected.pderiv_of_degree ((forest_bound L).1.trans_lt (hs.trans_lt hv)),map_zero]

theorem common_minor : u = v := by
  by_contra hu
  have := (q.room q.failure.prefix).1
  have := (q.gap_small hu).1
  have := H.limits
  omega

theorem panel (hx : x ∈ l) (ht : 3 ≤ t)
    (hp : HighCol.At (array (marks a r) h x) w (-(p r ^ t * G))) :
    ∃ N, Panel P strong e r z x w t G N := by
  have hd := root_precision q.toPair hx hp.dvd
  have hh (i) : p r ^ t ∣ (free (marks a r) (col a l h u v i)).coeff w := by
    apply factor_high
    apply high_columns q.toPair (free_graded _) (root_constant _ x)
    rw [root_coeff q.toPair hx hp.dvd,hp.coeff,neg_neg,H.minor_one q.totR,mul_one]
    exact high_power ..
  choose N hN using hh
  exact ⟨N,H,hx,ht,hp,hN⟩

theorem shifted_band : Three.Band a r (a-r+1) (marks a r) := by
  have := H.band.big
  have := H.repeated
  refine ⟨H.band.big,by omega,H.band.triple,by omega,by omega,H.band.mem,
    include_mark (by omega) (by omega) (by omega),H.band.bounded⟩

end Scene

namespace Panel
variable (D : Panel P strong e r z x w t G N)
include D

theorem precise :
    ∀ i, X^w ∣ (transformed a l h u v (free (marks a r))).coeff i :=
  root_precision q.toPair D.left D.front.dvd

theorem allowance (i : ℕ) : Thin (Three.charge r (a-r+1)) (2*(4-i)) (p r ^ t * N i) := by
  have hh : (free (marks a r) (forest u-forest v)).coeff w = 0 := by
    rw [D.common_minor,sub_self,map_zero,coeff_zero]
  rw [← D.column,remove_minor_at q.toPair (free_graded _) D.precise hh,
    D.minor_one q.totL,mul_one]
  exact D.shifted_band.columns q.toPair i w

theorem bound (i : ℕ) : Thin (Three.charge r (a-r+1)) (2*(4-i)-t) (N i) := by
  have h := thin_extract (D.allowance i)
  rwa [D.shifted_band.mark_price,mul_one] at h

theorem cost_two (hi : i ∈ marks a r) (hj : i ≠ r) : Three.charge r (a-r+1) i = 2 := by
  have := extra_bound D.repeated hi hj
  rw [Three.charge,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem vanish (hi : 3 ≤ i) : N i = 0 := by
  have hh : High (Three.charge r (a-r+1)) t (p r ^ t * N i) := by
    rw [High,map_mul,map_pow,cost_p,D.shifted_band.mark_price,pow_one,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  exact (mul_eq_zero.mp ((D.allowance i).zero hh
    (by have := D.power; omega))).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero _))

theorem quadratic (B : R) :
    (stage (transformed a l h u v (free (marks a r))) w).eval B =
      p r ^ t * (N 0 + N 1*B + N 2*B^2) := by
  let T := transformed a l h u v (free (marks a r))
  have hb : (stage T w).natDegree < 3 := by
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [stage_coeff,show T = transformed .. from rfl,transformed_coeff,D.column,
      D.vanish (by omega),mul_zero]
  rw [eval_eq_sum_range' hb]
  simp only [sum_range_succ,sum_range_zero,stage_coeff,T,transformed_coeff,D.column]
  ring

theorem equation :
    N 0 + N 1 * root (marks a r) x + N 2 * (root (marks a r) x)^2 = G := by
  apply mul_left_cancel₀ (pow_ne_zero t (MvPolynomial.X_ne_zero r : p r ≠ 0))
  rw [← D.quadratic,root,root_coeff q.toPair D.left D.front.dvd,D.front.coeff,
    neg_neg,D.minor_one q.totR,mul_one]

theorem packet : Packet (4*a+s+1) r w t (marks a r) (delta l h u v) (plugRoot a N) := by
  have hp : (free (marks a r) (p a)).coeff 0 = p a := by
    rw [free_p,ite_eq_left D.top,coeff_add,coeff_C_zero,coeff_C_mul_X_pow,
      ite_eq_right (by have := q.pos;omega),zero_add]
  refine ⟨zero_delta q.toPair,fun _ h => D.band.above h,D.band.mem,
    by have := D.power; omega,?_,?_⟩
  · rw [← cost_full (free (marks a r)) a]
    exact dvd_eval D.precise _
  have he := stage_eval_at _ _ (free (marks a r) (p a)) D.precise
  rw [hp,D.quadratic,cost_full] at he
  exact he.symm

end Panel
end StanleyM3.Four
