module
public import StanleyM3.Pairing.Profiles

/-! The marked comparison at cost mk, coefficient by coefficient in W.
The x-column is the maximum position in the top degree, and can be
any earlier present position in the next degree. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {f g : RTree → R} {ε : ℚ}

def deltaAt (k : ℕ) (l h : Multiset RTree) (g : RTree → R) (q : ℕ) : R :=
  (linProd (label k) g l - linProd (label k) g h).coeff q

theorem lin_left (g f : RTree → R) (l : Multiset RTree) (A : R) (hj : j ≤ l.card) :
    (linProd (fun z => A*g z) f l).coeff j =
      A^(l.card-j) * (linProd g f l).coeff j := by
  rw [← lin_reverse,coeff_reflect,revAt_le hj,lin_scale,← lin_reverse f,
    coeff_reflect,revAt_le hj]

theorem factorial_prev (hm : 1 ≤ m) : (m:R)*((m-1).factorial:R) = (m.factorial:R) := by
  rw [← Nat.cast_mul]
  exact congrArg Nat.cast (by
    have e := Nat.factorial_succ (m-1)
    rw [Nat.sub_add_cancel hm] at e
    exact e.symm)

theorem profile_degree (a m k L e i : ℕ) (l h : Multiset RTree)
    (ε : ℚ) (n q : ℕ) : (profile a m k L e i l h ε n q).natDegree ≤ n-q := by
  rw [profile,homPoly]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hd : (-1-C (scalar ε)*X : R[X]).natDegree ≤ 1 :=
    (natDegree_sub_le ..).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have hj' := Finset.mem_range.mp hj
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero]
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have hh : ((-1-C (scalar ε)*X : R[X])^(n-q-j)).natDegree ≤
      (n-q-j) * (-1-C (scalar ε)*X : R[X]).natDegree := natDegree_pow_le
  have ht := Nat.mul_le_mul_left (n-q-j) hd
  omega

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem poly_eq (hp : Prior l h k i) (z : ℚ) :
    profilePoly a m k L e 0 l h ε z m + (m:R[X])*profilePoly a m k L e i l h ε z (m-1) =
    C (m.factorial:R) * (linProd (fun x => (1+scalar z) * label k x) g l -
      linProd (fun x => (1+scalar z) * label k x) g h) := by
  apply scalar_ext
  intro w
  rw [eval_add,eval_mul,eval_natCast,p.profilePoly_eval p.zero_prior,p.profilePoly_eval hp,
    eval_mul,eval_C,eval_sub,lin_eval,lin_eval,
    ← mul_assoc (m:R),factorial_prev (by have := p.three;omega),← mul_add,p.equation hp]
  rfl

theorem profile_identity (hp : Prior l h k i) (hq : q < m) :
    profile a m k L e 0 l h ε m q + (m:R[X])*profile a m k L e i l h ε (m-1) q =
      (1+X)^(m-q)*C ((m.factorial:R)*deltaAt k l h g q) := by
  apply scalar_ext
  intro z
  have he := congrArg (fun P : R[X] => P.coeff q) (p.poly_eq hp z)
  rw [coeff_add,coeff_natCast_mul,profilePoly,profilePoly,tape_coeff _ hq.le,
    tape_coeff _ (by omega),coeff_C_mul,coeff_sub,
    lin_left _ _ _ _ (hq.le.trans_eq p.lenL.symm),lin_left _ _ _ _ (hq.le.trans_eq p.lenR.symm),
    p.lenL,p.lenR,← mul_sub,mul_left_comm] at he
  rw [eval_add,eval_mul,eval_natCast,eval_mul,eval_pow,eval_add,eval_one,eval_X,eval_C,
    deltaAt,coeff_sub]
  exact he

end Probe
end StanleyM3.Pairing

