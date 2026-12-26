module
public import StanleyM3.Three.Determinant

/-! Recover the signed sum weighted by the common residues, using
the quadratic comparisons. If two residues coincide the two equations
involving the remaining pair already suffice. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {S U V W D E H : R[X]}

/-- D,E,H are paired differences of normalized profiles. U,V,W are
the paired sums. The common prefix S has constant coefficient one. -/
structure System (n t : ℕ) (S : R[X]) (A B F : R) (U V W D E H : R[X]) : Prop where
  pos : 0 < t
  unit : S.coeff 0 = 1
  first : U.coeff 0 = 2*A
  second : V.coeff 0 = 2*B
  third : W.coeff 0 = 2*F
  zero : X^n ∣ D+E+H
  square : X^n ∣ U*D+V*E+W*H
  mixed : X^n ∣ C A*(S+X^t*U)*D + C B*(S+X^t*V)*E + C F*(S+X^t*W)*H
  last : X^n ∣ C A^2*(2*S+X^t*U)*(X^t*D) + C B^2*(2*S+X^t*V)*(X^t*E) +
    C F^2*(2*S+X^t*W)*(X^t*H)

namespace System
variable (p : System n t S A B F U V W D E H)
include p

theorem rotate : System n t S B F A V W U E H D := by
  refine ⟨p.pos,p.unit,p.second,p.third,p.first,?_,?_,?_,?_⟩
  · rw [add_rotate];exact p.zero
  · rw [add_rotate];exact p.square
  · rw [add_rotate];exact p.mixed
  rw [add_rotate];exact p.last

theorem repeat_sum (he : B = F) : X^n ∣ C A*D+C B*E+C F*H := by
  subst F
  have hz : (S+X^t*U).coeff 0 ≠ 0 := by
    rw [coeff_add,coeff_X_pow_mul',ite_eq_right (not_le.mpr p.pos),add_zero,p.unit]
    exact one_ne_zero
  apply cancel_cost hz
  convert dvd_sub p.mixed (dvd_mul_of_dvd_right
    (dvd_sub p.square (dvd_mul_of_dvd_right p.zero U)) (X^t*C B)) using 1
  ring

theorem det_unit (hab : A ≠ B) (haf : A ≠ F) (hbf : B ≠ F) :
    (det U V W (C A^2*(2*S+X^t*U)) (C B^2*(2*S+X^t*V)) (C F^2*(2*S+X^t*W))).coeff 0 ≠ 0 := by
  have hz (G : R) (T : R[X]) : (C G^2*(2*S+X^t*T)).coeff 0 = G^2*2 := by
    rw [← map_pow,coeff_C_mul,coeff_add,coeff_X_pow_mul',ite_eq_right (not_le.mpr p.pos),
      add_zero,two_mul,coeff_add,p.unit];ring
  rw [det_zero,hz,hz,hz,p.first,p.second,p.third,vandermonde]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab.symm))
    (sub_ne_zero.mpr haf.symm)) (sub_ne_zero.mpr hbf.symm)

theorem shifted (hab : A ≠ B) (haf : A ≠ F) (hbf : B ≠ F) :
    X^n ∣ X^t*D ∧ X^n ∣ X^t*E ∧ X^n ∣ X^t*H := by
  apply cancel_three _ _ p.last (p.det_unit hab haf hbf)
  · convert dvd_mul_of_dvd_right p.zero (X^t) using 1
    ring
  convert dvd_mul_of_dvd_right p.square (X^t) using 1
  ring

theorem recover : X^n ∣ C A*D+C B*E+C F*H := by
  by_cases hab : A = B
  · rw [add_rotate]; exact p.rotate.rotate.repeat_sum hab
  by_cases haf : A = F
  · rw [add_rotate,add_rotate]; exact p.rotate.repeat_sum haf.symm
  by_cases hbf : B = F
  · exact p.repeat_sum hbf
  obtain ⟨h₁,h₂,h₃⟩ := p.shifted hab haf hbf
  apply cancel_cost (p.unit.trans_ne one_ne_zero)
  convert dvd_sub p.mixed (dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ (C A*U))
    (dvd_mul_of_dvd_right h₂ (C B*V))) (dvd_mul_of_dvd_right h₃ (C F*W))) using 1
  ring

end System
end StanleyM3.Three

