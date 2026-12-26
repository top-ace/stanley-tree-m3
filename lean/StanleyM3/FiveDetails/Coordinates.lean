module
public import StanleyM3.FiveDetails.JunctionField
public import StanleyM3.Cross.Chain

/-! Free-coordinate identities for the factors and both partial derivatives, with all substitutions taken before passage to fractions. -/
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


def shiftedPart (a k : ℕ) (x : Fin m → RTree) (b : Fin m) (F : R) (i : ℕ) :=
  part (freePrice a k) i (subst a (shift a k (offset a k x b)) F)
def factor (a k : ℕ) (t : RTree) :=
  hat (StanleyM3.p a)+liftF (Cross.body a k t)+hat (StanleyM3.p (a-k))*hat (label k t)*X^k

theorem replace_self (hB : pderiv a B=1) (F : R) :
    pderiv a (subst a B F)=subst a B (pderiv a F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add F G h g => rw [map_add,map_add,h,g,map_add (pderiv a),map_add]
  | mul_X F i h =>
    rw [map_mul,pderiv_mul,h,pderiv_mul,map_add,map_mul,map_mul]
    by_cases hi : i=a
    · subst i;rw [subst_at,hB,pderiv_X_self,map_one]
    rw [subst_ne _ hi,pderiv_X_of_ne hi,map_zero]

variable (p : Point g x y q w j)
include p

theorem Point.coord_factor (b : Fin m) {t : RTree} (ht : t∈l+h) :
    coord a k x b t.Q=factor a k t := by
  have hk := g.positive
  have hs := g.short
  have ha : a-k≠a := by omega
  have hh := Cross.independent (g.maximal t ht) hk hs
  have hn : Pure k (label k t) := layer_pure ..
  have he : t.Q=StanleyM3.p a+Cross.body a k t+StanleyM3.p (a-k)*slope (a-k) t := by
    rw [Cross.body,tailQ,g.maximal t ht];ring
  have hv : subst a (shift a k (offset a k x b)) t.Q =
      StanleyM3.p a+Cross.body a k t+StanleyM3.p (a-k)*label k t := by
    rw [he,map_add,map_add,map_mul,subst_at,HighCol.fixed hh.1,subst_ne _ ha,
      HighCol.fixed (Cross.fixed_top (g.maximal t ht) hs).1,p.offset_value b ht,shift]
    ring
  have h₀ : cost (freePrice a k) (Cross.body a k t)=wt (Cross.body a k t) :=
    Cross.price_inactive hh.1 hh.2 0
  have h₁ : cost (freePrice a k) (label k t)=wt (label k t) :=
    Cross.price_inactive (Cross.pure_fixed hn (by omega : k<a))
      (Cross.pure_fixed hn (by omega : k<a-k)) 0
  change (cost _ (subst _ _ t.Q)).map emb=_
  rw [hv,map_add,map_add,map_mul,cost_p,cost_p,Cross.price_a,p.price_z,pow_zero,mul_one,
    mul_one,h₀,h₁,hn,Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    map_C,map_C,map_C,Polynomial.map_pow,map_X,← mul_assoc]
  rfl

theorem Point.coord_product (b : Fin m) :
    coord a k x b (core l h)=(∏ i,factor a k (x i))-(∏ i,factor a k (y i)) := by
  rw [core,← p.left,← p.right,Cross.forest_list,Cross.forest_list,map_sub,map_prod,map_prod]
  simp only [p.coord_factor b (p.inL _),p.coord_factor b (p.inR _)]

theorem Point.partial_x (b : Fin m) (F : R) (i : ℕ) :
    (coord a k x b (pderiv a F)).coeff i=emb (pderiv a (shiftedPart a k x b F i)) := by
  have ha : a-k≠a := by have := g.short;have := g.positive;omega
  rw [coord,transport_coeff,shiftedPart,Cross.zero_part (Cross.price_a ..),replace_self]
  rw [shift,map_sub,pderiv_mul,(p.offset_fixed b).1,StanleyM3.p,pderiv_X_self,pderiv_X_of_ne ha]
  ring

theorem Point.partial_z (b : Fin m) (F : R) (i : ℕ) :
    (coord a k x b (fixedZ a k x b F)).coeff i=emb (pderiv (a-k) (shiftedPart a k x b F i)) := by
  have ha : a-k≠a := by have := g.short;have := g.positive;omega
  have he : pderiv (a-k) (shift a k (offset a k x b))= -offset a k x b := by
    rw [shift,map_sub,pderiv_mul,(p.offset_fixed b).2,StanleyM3.p,pderiv_X_self,
      pderiv_X_of_ne ha.symm];ring
  rw [coord,transport_coeff,shiftedPart,Cross.zero_part p.price_z,Cross.subst_rule ha,he,
    fixedZ,map_sub,map_mul,HighCol.fixed (p.offset_fixed b).1,sub_eq_add_neg]
  simp only [_root_.neg_mul]

end StanleyM3.FiveDetails
