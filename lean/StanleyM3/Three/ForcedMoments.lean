module
public import StanleyM3.Three.MomentFaces

/-! Moment equations at orders strictly below the first product
order, together with the extra coefficients available at that order. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open MvPolynomial (pderiv)
open HighCol (At)

theorem lift_dvd {K : Type} [CommRing K] {U : K[X]}
    (h : X^w ∣ U) (he : U.coeff w = 0) : X^(w+1) ∣ U := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi
  · exact he
  exact X_pow_dvd_iff.mp h _ hi

namespace Stripped
variable (V : Stripped q r z S x w t G N)
include V

theorem force_base : X^(w+1) ∣ bracket l h sourceQ := by
  have he := face_zero (fun _ => V.above) V.mem V.first_row (by have := V.power;omega)
  rw [bracket_map] at he
  exact he

theorem force_slope (hi : i ∈ S) : X^(w+1) ∣ bracket l h (deriv i) := by
  have he := face_single (fun _ => V.above) V.mem hi V.first_row V.power
  rwa [first_pd] at he

theorem force_square : X^(w+1) ∣ bracket l h (fun x => sourceQ x*sourceQ x) := by
  have he := face_zero (fun _ => V.above) V.mem V.second_row (by have := V.power;omega)
  rw [← square_zero]
  exact he

theorem force_single (hi : i ∈ S) :
    X^(w+1) ∣ bracket l h (fun x => deriv i x*sourceQ x) := by
  have he := face_single (fun _ => V.above) V.mem hi V.second_row V.power
  apply cancel_two
  rw [← square_single]
  exact he

end Stripped

namespace OnCase
variable (V : OnCase q r z S x w G N δ)
include V

theorem force_double (hi : i ∈ S) (hj : j ∈ S) :
    X^(w+1) ∣ bracket l h (fun x => deriv i x * deriv j x) +
      bracket l h (fun x => Disjoint.mix i j x * sourceQ x) := by
  have he := face_double (fun _ => V.above) V.mem hi hj V.second_row
  apply cancel_two
  rw [← square_double]
  refine lift_dvd he.1 ?_
  have hz : clearMarks (secondHead a l h S N) = 0 := by
    rw [clear_second (V.zeroth V.empty 2),V.zeroth V.empty 1,mul_zero,neg_zero]
  change (geom (pderiv j (pderiv i _))).coeff w = _
  exact he.2.trans (by change (if i=r ∧ j=r then 2*clearMarks (secondHead a l h S N) else 0) = 0
                       rw [hz,mul_zero,ite_self])

theorem force_old (hi : i ∈ S) : X^(w+1) ∣ bracket l h (fun x => deriv z x * deriv i x) := by
  have he := V.force_double V.prev hi
  have hv : bracket l h (fun x => Disjoint.mix z i x * sourceQ x) = 0 := by
    rw [bracket_eq (g := fun _ => 0) ?_,constant_bracket q]
    intro y hy
    rw [Disjoint.mix,quadratic_zero (q.maximal _ hy) (by
      have := V.high
      have := V.bounded _ hi
      omega) V.top,map_zero,zero_mul]
  rwa [hv,add_zero] at he

theorem force_three (hi : i ∈ S) (hj : j ∈ S) :
    X^w ∣ bracket l h (fun x => Disjoint.mix i j x * deriv z x) ∧
      (bracket l h (fun x => Disjoint.mix i j x * deriv z x)).coeff w =
        (if i=r ∧ j=r then -(2*read z (N 1)) else 0) := by
  have hz : At (free S (pderiv z (sqSum l h))) w
      (p r^2 * pderiv z (secondHead a l h S N)) := by
    refine ⟨low_one V.second_row.dvd V.prev (V.above V.prev),?_⟩
    rw [sqSum,← free_pd V.prev (V.above V.prev),V.second_row.coeff,pd_extra V.ordered.ne']
    rfl
  have he := face_double (fun _ => V.above) V.mem hi hj hz
  have := V.high
  have := V.bounded _ hi
  have := V.bounded _ hj
  rw [triple_mixed q (by omega) (by omega) V.top] at he
  refine ⟨cancel_two he.1,?_⟩
  apply mul_left_cancel₀ (by norm_num : (2 : ℚ[X]) ≠ 0)
  rw [← coeff_C_mul,map_ofNat,he.2]
  have hh := read_second (a:=a) (l:=l) (h:=h) (S:=S)
    (V.zeroth V.empty 2) (V.vanishing₂ V.prev)
  rw [read] at hh
  rw [hh,mul_ite,mul_zero]

end OnCase

end StanleyM3.Three

