module
public import StanleyM3.Connected.Geometry

/-! Geometric substitution in the ring of cut labels. Using the identities
z = ξyt and (1+ξ)yt = 1 keeps the two formulas polynomial and makes them
available over a general commutative ring. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree HFT HFT.High
variable {A : Type} [CommRing A] (φ : ℚ →+* A) {ξ t z y : A}

def geometric (ξ t : A) : R →+* A := MvPolynomial.eval₂Hom φ fun i => ξ * t^i

theorem geometric_p (ξ t : A) (i : ℕ) : geometric φ ξ t (p i) = ξ * t^i :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem geometric_weight (ξ t : A) (F : R) :
    geometric φ ξ t F = eval₂ ((eval₂RingHom φ ξ).comp barR) t (wt F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp [geometric,wt,Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq,barR]
  | add F G h k => rw [map_add,map_add,eval₂_add,h,k]
  | mul_X F i h =>
    rw [map_mul,map_mul,eval₂_mul,h,geometric_p,wt_p,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,
      RingHom.comp_apply,bar_p,coe_eval₂RingHom,eval₂_X]

theorem geometric_pure {i : ℕ} {F : R} (hi : Pure i F) :
    geometric φ ξ t F = eval₂ φ ξ (barR F) * t^i := by
  rw [geometric_weight,hi,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
  rfl

theorem geometric_U (ξ t : A) (x : RTree) :
    geometric φ ξ t x.U = ξ * (1+ξ)^(x.order-1) * t^x.order := by
  rw [geometric_pure φ x.U_pure,bar_completion,(barred_values _).2,
    eval₂_mul,eval₂_X,eval₂_pow,eval₂_add,eval₂_one,eval₂_X]

def evaluate (z y : A) : ℚ[X][X] →+* A := eval₂RingHom (eval₂RingHom φ z) y

theorem evaluate_branch (x : RTree) :
    evaluate φ z y (branch x) = z + evaluate φ z y (S x) := by
  rw [branch,map_add,show evaluate φ z y (C X) = z by
    rw [evaluate,coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom,eval₂_X]]

/-- The identities (geo). The first coordinate is S, the second z+S. -/
theorem geometric_formulas (hz : ξ*(y*t) = z) (ht : (1+ξ)*(y*t) = 1) (x : RTree) :
    evaluate φ z y (S x) = y^x.order * geometric φ ξ t x.P ∧
    evaluate φ z y (branch x) = y^x.order * geometric φ ξ t x.Q := by
  induction x using RTree.induction with
  | h s ih =>
    have hp : evaluate φ z y (branchProduct s) = y^total s * geometric φ ξ t (forest s) := by
      induction s using Multiset.induction_on with
      | empty => simp [branchProduct]
      | @cons x s k =>
        rw [show branchProduct (x ::ₘ s) = branch x * branchProduct s by simp [branchProduct],
          map_mul,(ih x (Multiset.mem_cons_self ..)).2,
          k (fun a ha => ih a (Multiset.mem_cons_of_mem ha)),
          total_cons,forest_cons,map_mul,pow_add]
        ring
    have hs : evaluate φ z y (S (node s)) =
        y^(node s).order * geometric φ ξ t (node s).P := by
      rw [S_node,map_mul,hp,show evaluate φ z y X = y from eval₂_X _ _,
        order_node,P_node,pow_succ',mul_assoc]
    have hu : y^(node s).order * geometric φ ξ t (node s).U = z := by
      rw [geometric_U,order_node,Nat.add_sub_cancel]
      calc
        _ = ξ*(y*t)*((1+ξ)*(y*t))^total s := by rw [mul_pow,mul_pow,pow_succ,pow_succ]; ring
        _ = z := by rw [ht,hz,one_pow,mul_one]
    exact ⟨hs,by rw [evaluate_branch,hs,Q_eq,map_add,mul_add,hu,add_comm]⟩

/-- Compare a single weight layer in the two independent parameterizations.
The cut hypothesis excludes the unused index 0 of the ambient ring. -/
theorem geo_layer {F : R} {r : ℕ} (hF : cut r F = F) (i : ℕ) (hz : ξ*t = z) (ht : 1-z = t) :
    eval₂ φ z (geo (layer F i)) = eval₂ φ ξ (barR (layer F i)) * t^i := by
  have hfix : cut r (layer F i) = layer F i := by
    have e := congrArg (fun G : R[X] => G.coeff i) (cut_wt (r := r) F)
    rw [hF,coeff_map] at e
    exact e.symm
  have h (f : R) : eval₂ φ z (geo (cut r f)) = geometric φ ξ t (cut r f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [geo,geometric,cut,MvPolynomial.algebraMap_eq]
    | add f g hf hg => rw [map_add,map_add,eval₂_add,hf,hg,map_add]
    | mul_X f i hf =>
      rw [map_mul,map_mul,eval₂_mul,hf,map_mul]
      by_cases hi : 1 ≤ i ∧ i ≤ r
      · rw [cut_p hi.1 hi.2,geometric_p]
        obtain _|i := i
        · omega
        rw [geo_p,eval₂_mul,eval₂_X,eval₂_pow,eval₂_sub,eval₂_one,eval₂_X,ht,pow_succ',← mul_assoc ξ,hz]
      · have he : cut r (p i) = 0 := by simp [cut,p,hi]
        rw [he,map_zero,eval₂_zero,map_zero]
  rw [← geometric_pure φ (layer_pure F i),← hfix,h]

end StanleyM3.Connected

