module
public import StanleyM3.FiveDetails.TraceWeights

/-! The symmetric part of each low power is orthogonal to the leading derivative difference. -/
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
open Gamma (Parity pts Span)
variable (v₀ : Variation g x y q w q q)
include v₀

theorem Variation.parity (r : ℕ) :
    Parity (pts k x) q k r (fun i => remain k y i^(r+1)) (fun i => remain k x i^(r+1)) := by
  simpa only [Gamma.tune,Pairing.scalar,map_zero,zero_mul,add_zero,Function.comp_apply,remain]
    using (v₀.tuned 0).power v₀.above v₀.quadratic r

theorem Variation.gap_power (i : Fin m) (r : ℕ) :
    Agree (q+r*(k+1)) (remain k x i^(r+1)-remain k y i^(r+1)) 0 := by
  rw [← neg_sub]
  exact ((v₀.parity r).low i).vanish_neg

theorem Variation.mean_power (hr : n≤(r+2)*k) :
    Span (pts k x) (r+1)
      (fun i => emb (layer (remain k x i^(r+1)+remain k y i^(r+1)) n)) := by
  have hh := (v₀.parity r).even n hr
  simp_rw [add_comm (remain k x _ ^ _)]
  exact hh

theorem Variation.end_proportional :
    ∃ c : Fr,∀ i,emb (jump a q x y i)=Moments.alpha (pts k x) i*c := by
  have hs : q<q+k := by have := g.positive;omega
  obtain ⟨c,hc⟩ := v₀.proportional hs
  refine ⟨c,fun i => ?_⟩
  have hp : Pure q (jump a q x y i) := by rw [v₀.end_jump hs.le];exact layer_pure ..
  rw [← hc,coeff_liftF,Cross.layer_self hp]

theorem Variation.power_orthogonal (hr : r+3≤m) :
    Agree (q+(r+2)*k+1) (∑ i,jump a q x y i*
      (remain k x i^(r+1)+remain k y i^(r+1))) 0 := by
  have hs : q<q+k := by have := g.positive;omega
  have hp (i) : Pure q (jump a q x y i) := by rw [v₀.end_jump hs.le];exact layer_pure ..
  obtain ⟨c,hc⟩ := v₀.end_proportional
  apply agree_zero.mpr
  intro n hn
  rw [Pairing.layer_sum]
  by_cases hi : q≤n
  · have ht := (v₀.mean_power (by omega : n-q≤(r+2)*k)).orthogonal v₀.distinct (n:=0) (by omega)
    simp only [pow_zero,mul_one] at ht
    apply Pairing.emb_injective
    rw [map_zero,← mul_zero c,← ht,mul_sum,map_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_comm (jump ..),Path.layer_product_pure _ (hp i),ite_eq_left hi,map_mul,hc]
    ring
  exact sum_eq_zero fun i _ => by rw [mul_comm (jump ..),Path.layer_product_pure _ (hp i),
    ite_eq_right hi]

theorem Variation.chord (i : ℕ) :
    Agree w ((whole (remain k x)).coeff i) ((whole (remain k y)).coeff i) := by
  have hh := v₀.chord_low 0 i
  have he : Gamma.strand k 0=Gamma.rem k := by
    funext t
    simp [Gamma.strand,Pairing.scalar]
  rw [Gamma.chord,he,coeff_sub,agree_sub,← whole_eq _ v₀.left,← whole_eq _ v₀.right] at hh
  exact hh

theorem Variation.whole_low (hd : d+2≤m) :
    Agree ((m-2-d)*(k+1)) ((whole (remain k x)).coeff (d+2)) 0 := by
  change Agree _ ((whole (Gamma.rem k ∘ x)).coeff _) 0
  rw [whole_eq _ v₀.left,Pairing.lin_sel _ _ (by rw [g.lenL];exact hd),g.lenL,
    show m-(d+2)=m-2-d by omega]
  exact weight_sel (fun t ht => Gamma.rem_low (by rw [g.left _ ht];have := g.short;omega)) _

end StanleyM3.FiveDetails
