module
public import StanleyM3.FiveDetails.Multiple

/-! Leading product difference in the same two coordinates as the derivative. -/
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
open Cross (gapQ)
def leading (q k : ℕ) (x y : Fin m → RTree) (i : Fin m) :=
  layer ((x i).Q-(y i).Q) q * Gamma.discr x k i

variable (p : Point g x y q w j)
include p

theorem Point.leading_nonzero (i : Fin m) : leading q k x y i≠0 :=
  mul_ne_zero (p.diagonal i).2 (Gamma.discr_ne p.toMatching i)

theorem Point.leading_pure (i : Fin m) : Pure w (leading q k x y i) := by
  rw [← p.order]
  exact Pairing.pure_mul (layer_pure ..) (p.discr_pure i)

theorem Point.product_root (b : Fin m) :
    rootValue a x b (core l h) = -(∏ i,gapQ x y b i) := by
  rw [rootValue,core,← p.left,← p.right,Cross.forest_list,Cross.forest_list,map_sub,
    map_prod,map_prod,prod_eq_zero (mem_univ b) (by rw [Cross.attach_at (p.left_order b),sub_self]),
    zero_sub]
  exact congrArg Neg.neg (prod_congr rfl (fun i _ => Cross.attach_at (p.right_order i) _))

theorem Point.main_value (b : Fin m) :
    markValue a k w (core l h)=(1+StanleyM3.p (a-k))^(m-1)*leading q k x y b := by
  have hh : At (cost (freePrice a k) (gapQ x y b b)) q (layer ((y b).Q-(x b).Q) q) :=
    ⟨p.diagonal_cost b,by rw [p.diagonal_plain];rfl⟩
  have hv := (hh.mul (p.off_product b)).coeff
  rw [p.order,← map_mul,mul_prod_erase _ (gapQ x y b) (mem_univ b)] at hv
  rw [← p.root_eq b p.core_cost,p.product_root,part,map_neg,coeff_neg,hv,leading,
    Path.layer_sub,Path.layer_sub]
  ring

theorem Point.main_shape (b : Fin m) :
    part (freePrice a k) w (core l h)=(-StanleyM3.p a)^(m-1)*leading q k x y b := by
  have hp := p.leading_pure b
  have hm := p.many
  have hk := g.positive
  have ha := g.short
  have hs := p.small
  have hw := p.before
  have ht : (m-1)*a+a=m*a := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  have h₁ : Cross.Band ((m-1)*a) a (core l h) :=
    ⟨(agree_sub.mpr g.original).mono (by omega),(Cross.core_high g.toPair).trans ht.ge⟩
  have h₂ : Pure a (-StanleyM3.p a) := by rw [Pure,map_neg,wt_p,map_neg];ring
  have h₃ := Pairing.pure_mul (Pairing.pure_pow h₂ (m-1)) hp
  rw [Nat.mul_comm a] at h₃
  apply (h₁.part _ _).unique (Cross.Band.of_pure h₃ (by omega) (by omega))
    (by omega : 0<a-k) (by omega)
  rw [map_mul (subst ..) ((-StanleyM3.p a)^(m-1)),map_pow,map_neg,subst_at,neg_neg,
    HighCol.fixed (Cross.pure_fixed hp hs)]
  exact p.main_value b

theorem Point.gamma_lead (b : Fin m) :
    X^w ∣ coord a k x b (core l h) ∧
    (coord a k x b (core l h)).coeff w=emb (homogeneousTop a k (m-1) (leading q k x y b)) ∧
    leading q k x y b≠0 ∧ w≤a-k-1 := by
  refine ⟨transport_low p.core_cost _,?_,p.leading_nonzero b,by have := p.top;omega⟩
  rw [coord,transport_coeff,p.translate_part b p.core_cost,p.main_shape b,
    map_mul,map_pow,map_neg,subst_at,HighCol.fixed (Cross.pure_fixed (p.leading_pure b) p.small),
    shift,one_mul,neg_sub,homogeneousTop]

end StanleyM3.FiveDetails
