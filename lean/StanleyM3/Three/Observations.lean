module
public import StanleyM3.Three.Prefix
public import StanleyM3.Disjoint.RawMoments

/-! Normalize each large mark at its largest common prefix through k.
All shorter normalizations will be affine combinations of these. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv)
open scoped Classical
variable {q : Alpha a m s c k l h u v} {p z : Record q}

variable {f g : RTree → R[X]} {P : R[X]}

def marksBy (a : ℕ) := (Finset.range (a+1)).filter (fun i => a < 2*i)
def uniformMark (l h : Multiset RTree) (i n : ℕ) :=
  ∀ x ∈ l+h, ∀ y ∈ l+h, Agree n (pderiv i x.Q) (pderiv i y.Q)
def normAt (l h : Multiset RTree) (k i : ℕ) :=
  Nat.findGreatest (uniformMark l h i) k

theorem uniform_at (l h : Multiset RTree) (k i : ℕ) :
    uniformMark l h i (normAt l h k i) :=
  Nat.findGreatest_spec (Nat.zero_le k)
    (show uniformMark l h i 0 from fun _ _ _ _ _ hi => by omega)

theorem joint_all (q : Alpha a m s c k l h u v) :
    Joint l h k m (rawA k) (marksBy a) (rawB (normAt l h k)) := by
  refine raw_moments q (fun _ _ => Nat.findGreatest_le _) ?_ ?_
  · intro i hi
    simpa only [marksBy,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff] using hi
  exact fun _ hx _ hy _ _ => uniform_at _ _ _ _ _ hx _ hy

inductive Atom (a k : ℕ) (l h : Multiset RTree) : (RTree → R[X]) → Prop
  | one : Atom a k l h (fun _ => 1)
  | original : Atom a k l h (rawA k)
  | marked {i : ℕ} (hi : i ∈ marksBy a) : Atom a k l h (rawB (normAt l h k) i)

inductive Observable (a k : ℕ) (l h : Multiset RTree) : (RTree → R[X]) → Prop
  | atom {f : RTree → R[X]} : Atom a k l h f → Observable a k l h f
  | plus {f g : RTree → R[X]} : Observable a k l h f → Observable a k l h g →
      Observable a k l h (fun z => f z + g z)
  | scale {f : RTree → R[X]} (P : R[X]) : Observable a k l h f → Observable a k l h (fun z => P * f z)
  | congr {f g : RTree → R[X]} : Observable a k l h f → (∀ z ∈ l+h, f z = g z) → Observable a k l h g

theorem bracket_plus {S : Type} [CommRing S] (l h : Multiset RTree) (f g : RTree → S) :
    bracket l h (fun z => f z + g z) = bracket l h f + bracket l h g := by
  simp only [bracket,Multiset.sum_map_add]
  ring

theorem bracket_minus {S : Type} [CommRing S] (l h : Multiset RTree) (f g : RTree → S) :
    bracket l h (fun z => f z - g z) = bracket l h f - bracket l h g := by
  simp only [bracket,Multiset.sum_map_sub]
  ring

theorem atom_joint (q : Alpha a m s c k l h u v) (hf : Atom a k l h f) (hg : Atom a k l h g) :
    X^k ∣ bracket l h (fun z => f z * g z) := by
  have hJ := joint_all q
  have hm := q.three
  have hA : X^k ∣ bracket l h (rawA k) := by simpa using hJ.base (n := 1) (by omega)
  cases hf <;> cases hg
  · simpa using hJ.base (n := 0) (by omega)
  · simpa using hA
  · next h => simpa using hJ.single h (by omega)
  · simpa using hA
  · simpa only [sq] using hJ.base (n := 2) (by omega)
  · next h =>
    simpa only [pow_one,mul_comm] using hJ.alone (n := 1) h (by omega)
  · next h => simpa using hJ.single h (by omega)
  · next h => simpa using hJ.alone (n := 1) h (by omega)
  next i h j h' => exact hJ.pair h h' hm

namespace Observable

theorem test (hf : Observable a k l h f)
    (hh : ∀ T, Atom a k l h T → X^k ∣ bracket l h (fun z => T z * g z)) :
    X^k ∣ bracket l h (fun z => f z * g z) := by
  induction hf with
  | atom h => exact hh _ h
  | plus _ _ h₁ h₂ =>
    simp only [add_mul,bracket_plus]
    exact dvd_add h₁ h₂
  | scale P _ h =>
    simp only [mul_assoc,bracket_mul]
    exact dvd_mul_of_dvd_right h _
  | @congr f f' _ he ih =>
    rw [← bracket_eq (f := fun z => f z*g z) (g := fun z => f' z*g z)
      (fun z hz => congrArg (· * g z) (he z hz))]
    exact ih

theorem joint (q : Alpha a m s c k l h u v) (hf : Observable a k l h f)
    (hg : Observable a k l h g) : X^k ∣ bracket l h (fun z => f z * g z) := by
  apply hf.test
  intro T hT
  rw [show (fun z => T z * g z) = fun z => g z * T z from funext fun _ => mul_comm ..]
  exact hg.test (fun _ h => atom_joint q h hT)

theorem first (q : Alpha a m s c k l h u v) (hf : Observable a k l h f) :
    X^k ∣ bracket l h f := by simpa using hf.joint q (.atom .one)

theorem fixed (a k : ℕ) (l h : Multiset RTree) (P : R[X]) :
    Observable a k l h (fun _ => P) :=
  ((atom Atom.one).scale P).congr (fun _ _ => mul_one _)

theorem minus (hf : Observable a k l h f) (hg : Observable a k l h g) :
    Observable a k l h (fun z => f z - g z) :=
  (hf.plus (hg.scale (-1))).congr (fun _ _ => by ring)

end Observable
end StanleyM3.Three

