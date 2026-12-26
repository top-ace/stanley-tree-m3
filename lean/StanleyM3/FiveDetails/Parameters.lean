module
public import StanleyM3.FiveDetails.GammaLead

/-! The two marked variables as explicit parameters. The polynomial variable of the outer ring is the shifted maximum mark. -/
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


abbrev Series := Fr[X]
def zTerm (k : ℕ) (Z : Series) (t : RTree) := Z*hat (label k t)*X^k
def freeTerm (a k : ℕ) (Z : Series) (t : RTree) :=
  liftF (Cross.body a k t)+zTerm k Z t
def uniprod (L : Fin m → Series) := ∏ i,(X+C (L i))
def unidir (L U : Fin m → Series) :=
  ∑ i,C (U i)*∏ t ∈ univ.erase i,(X+C (L t))

def productPoly (a k : ℕ) (x y : Fin m → RTree) (Z : Series) :=
  uniprod (freeTerm a k Z ∘ x)-uniprod (freeTerm a k Z ∘ y)
def directionPoly (a k j : ℕ) (x y : Fin m → RTree) (b z : Fin m) (Z : Series) :=
  unidir (freeTerm a k Z ∘ x) (row a k j x y b z x)-
    unidir (freeTerm a k Z ∘ y) (row a k j x y b z y)
def peakX (a k : ℕ) (Z : Series) (t : RTree) := -freeTerm a k Z t

theorem uniprod_eval (L : Fin m → Series) (T : Series) :
    (uniprod L).eval T=∏ i,(T+L i) := by simp only [uniprod,eval_prod,eval_add,eval_X,eval_C]

theorem unidir_eval (L U : Fin m → Series) (T : Series) :
    (unidir L U).eval T=∑ i,U i*∏ t ∈ univ.erase i,(T+L t) := by
  simp only [unidir,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X]

theorem uniprod_dx (L : Fin m → Series) :
    derivative (uniprod L)=unidir L (fun _ => 1) := by
  simp only [uniprod,derivative_prod_finset,derivative_add,derivative_X,derivative_C,add_zero,
    unidir,map_one,one_mul,mul_one]

theorem factor_expand (a k : ℕ) (t : RTree) :
    hat (StanleyM3.p a)+freeTerm a k (hat (StanleyM3.p (a-k))) t=factor a k t := by
  rw [freeTerm,factor,zTerm,add_assoc]

variable (p : Point g x y q w j)
include p

theorem Point.product_poly (b : Fin m) :
    (productPoly a k x y (hat (StanleyM3.p (a-k)))).eval (hat (StanleyM3.p a))=
      coord a k x b (core l h) := by
  simp only [productPoly,eval_sub,uniprod_eval,Function.comp_apply,factor_expand,p.coord_product]

theorem Point.derivative_poly (b z : Fin m) :
    (directionPoly a k j x y b z (hat (StanleyM3.p (a-k)))).eval (hat (StanleyM3.p a))=
      direction a k j x y b z := by
  simp only [directionPoly,eval_sub,unidir_eval,Function.comp_apply,factor_expand,direction,
    markedRows,p.coord_factor b (p.inL _),p.coord_factor b (p.inR _)]

theorem Point.formal_dx (b : Fin m) :
    (derivative (productPoly a k x y (hat (StanleyM3.p (a-k))))).eval (hat (StanleyM3.p a))=
      coord a k x b (pderiv a (core l h)) := by
  have ht := Motion.top_free a k l h g.maximal
  change _=coord a k x b (Pairing.part a (core l h))
  rw [core,map_sub,ht.of_forest p.left,ht.of_forest p.right]
  simp only [productPoly,uniprod_dx,eval_sub,unidir_eval,Function.comp_apply,
    factor_expand,map_sub,map_sum,map_mul,map_prod,Pairing.part_apply,top_deriv (p.left_order _),
    top_deriv (p.right_order _),map_one,p.coord_factor b (p.inL _),p.coord_factor b (p.inR _)]

end StanleyM3.FiveDetails
