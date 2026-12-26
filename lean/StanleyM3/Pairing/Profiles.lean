module
public import StanleyM3.Pairing.Probe

/-! Polarization in the new position W, followed by the old mark z.
A profile is the coefficient of W^q with the ordered factorial n!.
Its remaining variable is z. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {e t : ℕ} {f g : RTree → R} {ε : ℚ}

def paid (a L e : ℕ) : Op :=
  shift e • part (a-L) - (if e = 0 then part a else 0)

def line (a k i : ℕ) (ε z : ℚ) : Op :=
  scalar z • part (a-k) + scalar (-1-ε*z) • part (a-i)

def block (a m k L e i : ℕ) (l h : Multiset RTree) (n q d : ℕ) : R :=
  (n.choose q : R) * polar (part (a-k)) (part (a-i)) (n-q) (m*k)
    ((paid a L e ^ q) (bigDelta l h)) d

def profile (a m k L e i : ℕ) (l h : Multiset RTree) (ε : ℚ) (n q : ℕ) :=
  homPoly (n-q) (block a m k L e i l h n q) X (-1-C (scalar ε)*X)

def tape (n : ℕ) (f : ℕ → R) : R[X] :=
  ∑ i ∈ range (n+1), C (f i)*X^i

theorem tape_coeff (f : ℕ → R) (hi : i ≤ n) : (tape n f).coeff i = f i := by
  rw [tape,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi)),
    coeff_C_mul_X_pow,ite_eq_left rfl]
  intro j _ hne
  rw [coeff_C_mul_X_pow,ite_eq_right hne.symm]

theorem tape_eval (f : ℕ → R) (n : ℕ) (z : R) :
    (tape n f).eval z = ∑ i ∈ range (n+1), z^i * f i := by
  rw [tape,eval_finsetSum]
  exact sum_congr rfl fun _ _ => by rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm]

def profilePoly (a m k L e i : ℕ) (l h : Multiset RTree) (ε z : ℚ) (n : ℕ) :=
  tape n (fun q => (profile a m k L e i l h ε n q).eval (scalar z))

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem paid_op : Direction a L (price a L e) (paid a L e) := by
  apply p.last_direction.sub
  split
  · exact p.top
  exact Direction.zero

theorem paid_apply (hx : x ∈ l+h) : paid a L e x.Q = effSlope a L e x := by
  rw [paid,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,part_apply,effSlope,slope]
  split
  · rw [part_apply,top_deriv (p.maximal x hx)]
  rfl

theorem line_op (hp : Prior l h k i) (z : ℚ) :
    Direction a L (price a L e) (line a k i ε z) :=
  ((p.free p.cover (.inl p.later)).scale (low_const _ _)).add
    ((p.free (hp.1.trans p.later).le (.inl (hp.1.trans p.later))).scale (low_const _ _))

theorem profile_eval (hp : Prior l h k i) (n q : ℕ) (z : ℚ) :
    (profile a m k L e i l h ε n q).eval (scalar z) =
      polar (paid a L e) (line a k i ε z) n (m*k) (bigDelta l h) q := by
  have hK := p.free p.cover (.inl p.later)
  have hI := p.free (hp.1.trans p.later).le (.inl (hp.1.trans p.later))
  have ht : -1-scalar ε * scalar z = scalar (-1-ε*z) := by simp [scalar]
  rw [profile,homPoly_eval,eval_X,eval_sub,eval_neg,eval_one,eval_mul,eval_C,eval_X,ht,
    polar,mixedPart,line,polar_eq hK hI (low_const L _) (low_const L _)
      (pure_scalar _) (pure_scalar _),homogeneous,homogeneous,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [block,mul_left_comm]

theorem profilePoly_eval (hp : Prior l h k i) (n : ℕ) (z w : ℚ) :
    (profilePoly a m k L e i l h ε z n).eval (scalar w) =
      (n.factorial : R)*T (m*k) n l h (raw a k L e i ε z w) := by
  have ho := p.line_op hp z
  rw [profilePoly,tape_eval]
  have hh := polar_T (f := effSlope a L e)
    (g := fun x => scalar z * slope (a-k) x + scalar (-1-ε*z) * slope (a-i) x)
    p.toPair p.paid_op ho (fun _ hx => p.paid_apply hx)
    (fun _ _ => by rw [line,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul];rfl) w 1 n (m*k)
  simp only [homogeneous,show scalar 1 = 1 from map_one _,one_pow,mul_one,one_mul] at hh
  simp only [p.profile_eval hp]
  exact hh

end Probe
end StanleyM3.Pairing

