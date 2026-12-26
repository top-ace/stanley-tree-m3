module
public import StanleyM3.Cross.JetLift

/-! Taking the relative derivative in the paid variable preserves the principal coefficient. -/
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


open Pairing (CostLow)
variable {D : ℕ → ℕ} {z : RTree}

theorem relative_apply (a r : ℕ) (z : RTree) (F : R) :
    relative a r z F = pderiv r F - slope r z * pderiv a F := rfl

theorem cost_near (hf : CostLow D n F) (hh : CostLow D (n+1) (G-F)) :
    CostLow D n G ∧ part D n G = part D n F := by
  constructor
  · simpa only [sub_add_cancel] using (hh.mono (Nat.le_succ _)).add hf
  apply sub_eq_zero.mp
  have he := X_pow_dvd_iff.mp hh n (Nat.lt_succ_self _)
  rwa [map_sub,coeff_sub] at he

theorem first_close (hd : D a=0) (hf : CostLow D (n+1) F) (z : RTree) (r : ℕ) :
    CostLow D (n+1) (relative a r z F - pderiv r F) := by
  rw [relative_apply,sub_right_comm,sub_self]
  exact (low_zero ..).sub ((zero_cost_pd hd hf 1).left _)

theorem second_close (hd : D a=0) (hf : CostLow D (n+1) F)
    (hf' : CostLow D (n+1) (pderiv r F)) (z : RTree) :
    CostLow D (n+1) (relative a r z (relative a r z F) - pderiv r (pderiv r F)) := by
  have hv := first_close hd ((first_close hd hf z r).add hf') z r
  rw [sub_add_cancel] at hv
  have he : CostLow D (n+1) (pderiv r (relative a r z F) - pderiv r (pderiv r F)) := by
    rw [relative_apply,map_sub,sub_right_comm,sub_self,pderiv_mul,MvPolynomial.pderiv_comm r a]
    exact (low_zero ..).sub (((zero_cost_pd hd hf 1).left _).add
      ((zero_cost_pd hd hf' 1).left _))
  simpa only [sub_add_sub_cancel] using hv.add he

theorem zero_partial (hd : D r=0) (hf : CostLow D n F) :
    CostLow D n (pderiv r F) := zero_cost_pd hd hf 1

theorem zero_part (hd : D r=0) (F : R) (n : ℕ) :
    pderiv r (part D n F) = part D n (pderiv r F) := by
  rw [part,Pairing.cost_partial,hd,ite_eq_left (Nat.zero_le _),Nat.sub_zero];rfl

theorem close_z (ha : D a=0) (hz : D r=0)
    (hh : CostLow D n F) (he : pderiv a (part D n F)=0) (z : RTree) :
    CostLow D n (relative a r z F) ∧
      part D n (relative a r z F) = pderiv r (part D n F) := by
  rw [zero_part ha] at he
  rw [zero_part hz]
  apply cost_near (zero_partial hz hh)
  rw [relative_apply,sub_right_comm,sub_self]
  exact (low_zero ..).sub ((next_cost (zero_partial ha hh) he).left _)

include q

theorem Edge.paid1 (b : Fin m) :
    CostLow (freePrice a k) (w-g) (relative a (a-j) (x b) (core l h)) ∧
      part (freePrice a k) (w-g) (relative a (a-j) (x b) (core l h)) =
      part (freePrice a k) (w-g) (pderiv (a-j) (core l h)) :=
  cost_near q.fee1 (first_close (price_a ..)
    (q.free_cost.mono (by have := q.twog;have := q.advance;omega)) ..)

theorem Edge.paid2 (b : Fin m) :
    CostLow (freePrice a k) (w-(g+g)) (relative a (a-j) (x b)
      (relative a (a-j) (x b) (core l h))) ∧
      part (freePrice a k) (w-(g+g)) (relative a (a-j) (x b)
        (relative a (a-j) (x b) (core l h))) =
      part (freePrice a k) (w-(g+g)) (pderiv (a-j) (pderiv (a-j) (core l h))) := by
  have hg := q.advance
  have hw := q.twog
  exact cost_near q.fee2 (second_close (price_a ..) (q.free_cost.mono (by omega))
    (q.fee1.mono (by omega)) _)

end StanleyM3.Cross
