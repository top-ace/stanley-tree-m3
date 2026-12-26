module
public import StanleyM3.FiveDetails.Parameters

/-! The root derivative formula can first be proved as a polynomial identity, without divisions. -/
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


def spacing (a k : ℕ) (x y : Fin m → RTree) (Z : Series) (i t : Fin m) :=
  freeTerm a k Z (y t)-freeTerm a k Z (x i)

theorem root_at_index (L U : Fin m → Series) (i : Fin m) :
    (unidir L U).eval (-L i)=U i* (derivative (uniprod L)).eval (-L i) := by
  have he (V : Fin m → Series) : (unidir L V).eval (-L i)=V i*
      ∏ t ∈ univ.erase i,(-L i+L t) := by
    rw [unidir_eval,sum_eq_single_of_mem i (mem_univ i)]
    intro t _ ht
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm ht,mem_univ _⟩)
      (by rw [neg_add_cancel]),mul_zero]
  rw [uniprod_dx,he,he,one_mul]

theorem root_product (a k : ℕ) (x y : Fin m → RTree) (Z : Series) (i : Fin m) :
    (productPoly a k x y Z).eval (peakX a k Z (x i))=-(∏ t,spacing a k x y Z i t) := by
  rw [productPoly,eval_sub,uniprod_eval,uniprod_eval,
    prod_eq_zero (mem_univ i) (by rw [Function.comp_apply,peakX,neg_add_cancel]),zero_sub]
  simp only [Function.comp_apply,peakX,spacing,sub_eq_neg_add]

theorem root_direction (a k j : ℕ) (x y : Fin m → RTree) (b z : Fin m) (Z : Series) (i : Fin m) :
    (directionPoly a k j x y b z Z).eval (peakX a k Z (x i)) =
    row a k j x y b z x i * (derivative (productPoly a k x y Z)).eval (peakX a k Z (x i)) +
      ∑ t,(row a k j x y b z x i-row a k j x y b z y t)*
        ∏ v ∈ univ.erase t,spacing a k x y Z i v := by
  have he := root_at_index (freeTerm a k Z ∘ x) (row a k j x y b z x) i
  rw [Function.comp_apply] at he
  rw [directionPoly,eval_sub,productPoly,map_sub,eval_sub,peakX,he,mul_sub,
    uniprod_dx (freeTerm a k Z ∘ y),unidir_eval,unidir_eval]
  simp only [one_mul,Function.comp_apply,spacing,sub_eq_neg_add
    (freeTerm a k Z (_ : RTree)),sub_mul,sum_sub_distrib,← mul_sum]
  ring

variable (p : Point g x y q w j)
include p

theorem Point.same_spacing (i : Fin m) (Z : Series) :
    spacing a k x y Z i i=liftF (Cross.body a k (y i))-liftF (Cross.body a k (x i)) := by
  rw [spacing,freeTerm,freeTerm,zTerm,zTerm,p.same,add_sub_add_right_eq_sub]

theorem Point.spacing_eq (b i t : Fin m) :
    spacing a k x y (hat (StanleyM3.p (a-k))) i t=
      coord a k x b (Cross.gapQ x y i t) := by
  rw [Cross.gapQ,tailQ,tailQ,p.left_order,p.right_order,sub_sub_sub_cancel_right,map_sub,
    p.coord_factor b (p.inR t),p.coord_factor b (p.inL i),← factor_expand,← factor_expand,
    add_sub_add_left_eq_sub];rfl

theorem Point.spacing_ne (i t : Fin m) : spacing a k x y (hat (StanleyM3.p (a-k))) i t≠0 := by
  rw [p.spacing_eq i i t]
  have hx : pderiv a (Cross.gapQ x y i t)=0 := by
    rw [Cross.gapQ,tailQ,tailQ,p.left_order,p.right_order,sub_sub_sub_cancel_right,map_sub,
      top_deriv (p.left_order i),top_deriv (p.right_order t),sub_self]
  intro he
  have hv (n : ℕ) : part (freePrice a k) n (Cross.gapQ x y i t)=0 := by
    have hh := congrArg (fun H : Series => H.coeff n) he
    rw [coord] at hh
    change (transport _ _ _ _).coeff n=(0:Series).coeff n at hh
    rw [transport_coeff,HighCol.fixed hx,coeff_zero] at hh
    exact Pairing.emb_injective (by rw [hh,map_zero])
  by_cases ht : t=i
  · subst t
    have hh := hv q
    rw [part,p.diagonal_plain] at hh
    exact (p.diagQ i).2 hh
  have hh := hv k
  rw [part,(p.gap_at i t).coeff] at hh
  exact mul_ne_zero (one_plus_ne _) (p.node_ne ht) hh

end StanleyM3.FiveDetails
