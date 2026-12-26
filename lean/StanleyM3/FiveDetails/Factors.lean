module
public import StanleyM3.FiveDetails.Point

/-! The diagonal is unmarked, and each other free factor starts with the label gap times one plus the free mark. -/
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
variable (p : Point g x y q w j)

open Cross (gapQ)
include p

theorem Point.decomposition (i t : Fin m) {n : ℕ} (hn : n ≤ k) :
    (cost (freePrice a k) (gapQ x y i t)).coeff n =
      layer ((y t).P-(x i).P) n + StanleyM3.p (a-k)*layer (nodes k x t-nodes k x i) n := by
  have hl := g.short
  rw [gapQ,map_sub,freePrice,Cross.line_price (p.left_order i) g.positive hl,
    Cross.line_price (p.right_order t) g.positive hl,pow_zero,mul_one,
    coeff_sub,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,← p.node_diff,Path.layer_sub,
    Path.layer_sub,← p.slope_pair t]
  change layer _ _+_ - (layer _ _+_) = _
  rw [Cross.body_low (p.right_order t) (by omega),Cross.body_low (p.left_order i) (by omega)]
  simp only [layer,slopeAt]
  ring

theorem Point.gap_at (i t : Fin m) :
    At (cost (freePrice a k) (gapQ x y i t)) k
      ((1+StanleyM3.p (a-k))*(nodes k x t-nodes k x i)) := by
  refine ⟨X_pow_dvd_iff.mpr ?_,?_⟩
  · intro n hn
    rw [p.decomposition _ _ hn.le,layer_pure_zero (p.node_pure ..) hn.ne,Path.layer_sub]
    have he : layer (y t).P n=layer (x i).P n :=
      g.failure.prefix n hn _ (p.inR t) _ (p.inL i)
    rw [he];ring
  rw [p.decomposition _ _ le_rfl,Cross.layer_self (p.node_pure ..),Path.layer_sub]
  change (label k (y t)-label k (x i))+_ = _
  rw [p.same]
  unfold nodes;ring

theorem Point.diagonal_plain (i : Fin m) :
    cost (freePrice a k) (gapQ x y i i)=wt ((y i).Q-(x i).Q) := by
  have hh := g.short
  have hp := g.positive
  rw [gapQ,tailQ,tailQ,p.right_order,p.left_order,sub_sub_sub_cancel_right,freePrice]
  apply Cross.price_inactive
  · rw [map_sub,top_deriv (p.right_order i),top_deriv (p.left_order i),sub_self]
  rw [map_sub,show pderiv (a-k) (y i).Q=pderiv (a-k) (x i).Q from p.slope_pair i,sub_self]

theorem Point.diagonal_cost (i : Fin m) :
    CostLow (freePrice a k) q (gapQ x y i i) := by
  rw [Pairing.CostLow,p.diagonal_plain]
  simpa only [sub_zero] using agree_iff.mp (p.diagQ i).1

theorem Point.core_cost : CostLow (freePrice a k) w (core l h) :=
  p.improve (Cross.price_a ..) (⟨0,by have := g.three;omega⟩ : Fin m)
    (p.diagonal_cost _) (fun i => (p.gap_at _ i).dvd)

theorem Point.off_product (i : Fin m) :
    At (cost (freePrice a k) (∏ t ∈ univ.erase i,gapQ x y i t)) ((m-1)*k)
      ((1+StanleyM3.p (a-k))^(m-1)*Gamma.discr x k i) := by
  have hh := Cross.at_finset (univ.erase i)
    (d:=fun _ => k) (f:=fun t => cost (freePrice a k) (gapQ x y i t))
    (fun t _ => p.gap_at i t)
  rw [← map_prod,sum_const,prod_mul_distrib,prod_const,
    card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,smul_eq_mul] at hh
  exact hh

theorem Point.other_product (hi : i₀ ≠ b) :
    CostLow (freePrice a k) (q+(m-2)*k) (∏ t ∈ univ.erase i₀,gapQ x y b t) := by
  have hm : b∈univ.erase i₀ := mem_erase.mpr ⟨hi.symm,mem_univ _⟩
  rw [← mul_prod_erase _ _ hm]
  apply (p.diagonal_cost b).mul
  have hh := Cross.cost_prod (S:=(univ.erase i₀).erase b) (d:=freePrice a k)
    (f:=gapQ x y b) (v:=fun _ => k) (fun t _ => (p.gap_at b t).dvd)
  rwa [sum_const,card_erase_of_mem hm,card_erase_of_mem (mem_univ i₀),card_univ,
    Fintype.card_fin,smul_eq_mul,show m-1-1=m-2 by omega] at hh

theorem Point.anchor_zero (i : Fin m) :
    (cost (freePrice a k) (-tailQ (x i))).coeff 0= -(1+StanleyM3.p (a-k)) := by
  have hk := g.short
  rw [map_neg,coeff_neg,freePrice,Cross.line_price (p.left_order i) g.positive hk,
    pow_zero,mul_one,coeff_add,coeff_C_mul]
  change -(layer _ 0+_*layer _ 0)=_
  rw [Cross.body_low (p.left_order i) (by omega),P_zero,
    Pairing.slope_at_zero (p.left_order i) hk,Pairing.bit,ite_eq_left
      (g.onepair.2.1.actual (p.inL i)),Pairing.scalar,map_one,mul_one]

end StanleyM3.FiveDetails
