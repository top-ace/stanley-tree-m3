module
public import StanleyM3.FiveDetails.Restore

/-! The affine correction through two chosen labels, with denominator cleared at original weight k. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}


def gap (k : ℕ) (x : Fin m → RTree) (b i : Fin m) := nodes k x i-nodes k x b
def den (k : ℕ) (x : Fin m → RTree) (b z : Fin m) := 2*gap k x b z
def adj (a k j : ℕ) (x y : Fin m → RTree) (b z : Fin m) : Op :=
  den k x b z • Pairing.part (a-j) -
  gap k x b z • (both a j x y b • Pairing.part a) -
  (both a j x y z-both a j x y b) •
    (Pairing.part (a-k)-slopeAt a k x b • Pairing.part a)

def cleared (a k j : ℕ) (x y : Fin m → RTree) (b z i : Fin m) (B : R) :=
  den k x b z * B - gap k x b z * both a j x y b -
    (both a j x y z-both a j x y b)*gap k x b i

theorem adj_apply (F : R) : adj a k j x y b z F =
    den k x b z * pderiv (a-j) F - gap k x b z * (both a j x y b * pderiv a F) -
    (both a j x y z-both a j x y b)*(pderiv (a-k) F-slopeAt a k x b*pderiv a F) := rfl

variable (p : Point g x y q w j)
include p

theorem Point.den_pure (b z : Fin m) : Pure k (den k x b z) := by
  rw [den,gap,Pure,map_mul,map_ofNat,(show wt (nodes k x z-nodes k x b)=_ from p.node_pure z b),
    map_mul,map_ofNat,mul_assoc]

theorem Point.den_ne (hbz : b≠z) : den k x b z≠0 :=
  mul_ne_zero (by norm_num) (p.node_ne hbz.symm)

theorem Point.den_start (hbz : b≠z) : Starts k (den k x b z) :=
  ⟨(Pairing.weight_pure (p.den_pure b z)).low,
    (Cross.layer_self (p.den_pure b z)).trans_ne (p.den_ne hbz)⟩

theorem Point.top_fixed (i : Fin m) :
    pderiv a (slopeAt a k x i)=0 ∧ pderiv (a-k) (slopeAt a k x i)=0 :=
  p.zder.constant p (p.inL i)

theorem Point.gap_fixed (b i : Fin m) :
    pderiv a (gap k x b i)=0 ∧ pderiv (a-k) (gap k x b i)=0 := by
  rw [gap,← p.node_diff]
  simp only [map_sub,(p.top_fixed _).1,(p.top_fixed _).2,sub_self,and_self]

theorem Point.den_fixed (b i : Fin m) :
    pderiv a (den k x b i)=0 ∧ pderiv (a-k) (den k x b i)=0 := by
  rw [den,two_mul]
  simp only [map_add,(p.gap_fixed ..).1,(p.gap_fixed ..).2,add_zero,and_self]

theorem Point.both_fixed (i : Fin m) :
    pderiv a (both a j x y i)=0 ∧ pderiv (a-k) (both a j x y i)=0 := by
  simp only [both,slopeAt,map_add,(p.slope_null (p.inL _)).1,(p.slope_null (p.inR _)).1,
    (p.slope_null (p.inL _)).2,(p.slope_null (p.inR _)).2,add_zero,and_self]

theorem Point.adjust (b z : Fin m) : Motion a k l h (adj a k j x y b z) := by
  have ht := Motion.top_free _ k _ _ g.maximal
  refine ((p.new.mul (p.den_fixed b z).1 (p.den_fixed b z).2).sub
    ((ht.mul (p.both_fixed b).1 (p.both_fixed b).2).mul
      (p.gap_fixed b z).1 (p.gap_fixed b z).2)).sub
    ((p.zder.sub (ht.mul (p.top_fixed b).1 (p.top_fixed b).2)).mul ?_ ?_)
  · rw [map_sub,(p.both_fixed _).1,(p.both_fixed _).1,sub_self]
  rw [map_sub,(p.both_fixed _).2,(p.both_fixed _).2,sub_self]

theorem Point.adj_left (b z i : Fin m) : move (adj a k j x y b z) x i =
    cleared a k j x y b z i (slopeAt a j x i) := by
  rw [move,adj_apply,top_deriv (p.left_order i),mul_one,mul_one,cleared,
    show gap k x b i=_ from (p.node_diff i b).symm];rfl

theorem Point.adj_right (b z i : Fin m) : move (adj a k j x y b z) y i =
    cleared a k j x y b z i (slopeAt a j y i) := by
  rw [move,adj_apply,top_deriv (p.right_order i),mul_one,mul_one,cleared,
    show gap k x b i=_ from (p.node_diff i b).symm,← p.slope_pair i];rfl

theorem Point.adj_change (b z : Fin m) :
    change (adj a k j x y b z) x y = fun i => den k x b z*jump a j x y i := by
  funext i
  rw [change,p.adj_left,p.adj_right,cleared,cleared,jump];ring

theorem Point.adj_zero (b z : Fin m) :
    joint (adj a k j x y b z) x y b=0 ∧ joint (adj a k j x y b z) x y z=0 := by
  simp only [joint,p.adj_left,p.adj_right,cleared,den,both,gap,sub_self]
  constructor <;> ring

end StanleyM3.FiveDetails
