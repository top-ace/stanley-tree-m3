module
public import StanleyM3.FiveDetails.Tangent

/-! Read the point of tangency by subtracting the common lower part from each factor. -/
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


def clearMarks (a k : ℕ) := (subst a 0).comp (subst (a-k) 0)
def center (a k : ℕ) (x : Fin m → RTree) (b : Fin m) :=
  offset a k x b-Pairing.initial (x b).P k

theorem clear_fixed (hx : pderiv a F=0) (hz : pderiv (a-k) F=0) : clearMarks a k F=F := by
  change subst a 0 (subst (a-k) 0 F)=F
  rw [HighCol.fixed hz,HighCol.fixed hx]

theorem clear_layer (a k : ℕ) (F : R) (n : ℕ) :
    layer (clearMarks a k F) n=clearMarks a k (layer F n) := by
  change layer (subst a 0 (subst (a-k) 0 F)) n=_
  rw [subst_layer,subst_layer];rfl

theorem clear_zero (F : R) (a : ℕ) : pderiv a (subst a 0 F)=0 := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add F G h₁ h₂ => rw [map_add,map_add,h₁,h₂,add_zero]
  | mul_X F i ih =>
    rw [map_mul,pderiv_mul,ih,zero_mul,zero_add]
    by_cases hi : i=a
    · subst i;rw [subst_at,map_zero,mul_zero]
    rw [subst_ne _ hi,pderiv_X_of_ne hi,mul_zero]

theorem clear_cost (ha : a-k≠a) (F : R) :
    cost (freePrice a k) (clearMarks a k F)=wt (clearMarks a k F) := by
  change cost _ (subst a 0 (subst (a-k) 0 F))=_
  refine Cross.price_inactive (clear_zero ..) ?_ 0
  rw [subst_deriv ha,clear_zero,map_zero]

theorem clear_a (ha : a-k≠a) : clearMarks a k (StanleyM3.p a)=0 := by
  change subst a 0 (subst (a-k) 0 (StanleyM3.p a))=0
  rw [subst_ne _ ha.symm,subst_at]

theorem clear_z (a k : ℕ) : clearMarks a k (StanleyM3.p (a-k))=0 := by
  change subst a 0 (subst (a-k) 0 (StanleyM3.p (a-k)))=0
  rw [subst_at,map_zero]

variable (p : Point g x y q w j)
include p

theorem Point.center_zero (b : Fin m) :
    (cost (freePrice a k) (center a k x b)).coeff 0=0 := by
  have hs := g.short
  have hh : (wt (Pairing.initial (x b).P k)).natDegree≤k :=
    Pairing.initial_degree _ (by omega)
  have h₀ := Cross.price_inactive (p.offset_fixed b).1 (p.offset_fixed b).2 0
  have h₁ := Cross.price_inactive
    (Connected.pderiv_of_degree (hh.trans_lt (by omega : k<a)))
    (Connected.pderiv_of_degree (hh.trans_lt (by omega : k<a-k))) 0
  rw [center,map_sub,freePrice,h₀,h₁,coeff_sub]
  exact sub_eq_zero.mpr ((p.offset_zero b).trans (Pairing.initial_const _ g.positive).symm)

theorem Point.read_sample (b : Fin m) (hh : CostLow (freePrice a k) n F) :
    part (freePrice a k) n (sample a k (center a k x b) F)=
      sample a k 0 (part (freePrice a k) n F) := by
  rw [sample_apply,sample_apply,Cross.eval_prefix (Cross.price_a ..) (by simp) (p.center_zero b)
    (Cross.subst_low_cost p.price_z hh _),part_subst p.price_z (by simp)]

theorem Point.at_rem (b : Fin m) {t : RTree} (ht : t ∈ l+h) :
    sample a k (center a k x b) t.Q=clearMarks a k (Gamma.rem k t) := by
  have hs := g.short
  have hk := g.positive
  have ha : a-k≠a := by omega
  have h₁ := Cross.independent (g.maximal t ht) hk hs
  have h₂ := Cross.fixed_top (g.maximal t ht) hs
  have h₃ : (wt (Pairing.initial t.P (k+1))).natDegree≤k :=
    Pairing.initial_degree _ le_rfl
  have he : t.Q=StanleyM3.p a+Cross.body a k t+StanleyM3.p (a-k)*slope (a-k) t := by
    rw [Cross.body,tailQ,g.maximal t ht];ring
  rw [Gamma.rem,he,map_add,map_add,map_mul,sample_a ha,sample_z,
    sample_fixed h₁.1 h₁.2,sample_fixed h₂.1 h₂.2,map_sub,map_add,map_add,map_mul,clear_a ha,
    clear_z,zero_mul,add_zero,zero_add,clear_fixed h₁.1 h₁.2,
    clear_fixed (Connected.pderiv_of_degree (h₃.trans_lt (by omega : k<a)))
      (Connected.pderiv_of_degree (h₃.trans_lt (by omega : k<a-k))),
    center,Pairing.initial_common g.toGamma (p.inL b) ht,p.offset_value b ht,
    Pairing.initial,Pairing.initial,sum_range_succ,label]
  ring

end StanleyM3.FiveDetails
