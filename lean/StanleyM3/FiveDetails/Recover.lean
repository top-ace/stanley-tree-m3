module
public import StanleyM3.FiveDetails.Anchor

/-! Genuine-root recovery for the shared case. The interval may depend on the free layer being recovered. -/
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

open Cross (Band)
def markValue (a k n : ℕ) (F : R) :=
  subst a (-(1+StanleyM3.p (a-k))) (part (freePrice a k) n F)

include p
theorem Point.root_eq (b : Fin m) (hf : CostLow (freePrice a k) n F) :
    part (freePrice a k) n (rootValue a x b F)=markValue a k n F := by
  apply Cross.eval_prefix (Cross.price_a ..) _ (p.anchor_zero b) hf
  rw [map_neg,map_add,map_one,cost_p,p.price_z,pow_zero,mul_one,map_neg,map_add,map_one]

theorem Point.recover (b : Fin m)
    (hh : CostLow (freePrice a k) n (rootValue a x b F))
    (hB : ∀ i,i<n → ∃ d,Band d a (part (freePrice a k) i F)) :
    CostLow (freePrice a k) n F := by
  apply X_pow_dvd_iff.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have h₀ : CostLow (freePrice a k) i F := X_pow_dvd_iff.mpr fun t ht => ih t ht (ht.trans hi)
    obtain ⟨d,hd⟩ := hB i hi
    have hk := g.short
    have hp := g.positive
    apply hd.recover (by omega : 0<a-k) (by omega)
    exact (p.root_eq b h₀).symm.trans (X_pow_dvd_iff.mp hh i hi)

theorem Point.raw_band :
    Band ((m-2)*a+j) a (pderiv (a-j) (core l h)) := by
  have hm := p.many
  have hj := p.budget.trans_lt p.small
  have he : (m-2)*a+a=(m-1)*a := by rw [← Nat.succ_mul,show (m-2).succ=m-1 by omega]
  have ht : (m-1)*a+a=m*a := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  have hh := (agree_sub.mpr g.original).pd (a-j)
  rw [map_zero] at hh
  exact ⟨hh.mono (by omega),(pd_bound (Cross.core_high g.toPair) (a-j)).trans (by omega)⟩

theorem Point.new_cross (b t : Fin m) :
    Agree 1 (move (Pairing.part (a-j)) x b - move (Pairing.part (a-j)) y t) 0 := by
  apply agree_sub.mpr
  intro d hd
  rw [show d=0 by omega]
  exact p.slope_at_zero b t

omit p
variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.raw_cost (hn : n+k≤w+1) (ht : n≤μ+(m-1)*k) :
    CostLow (freePrice a k) n (pderiv (a-j) (core l h)) := by
  have hk := g.positive
  obtain ⟨b,_⟩ := v₀.witness
  apply v₀.recover b
  · exact v₀.new.root_low v₀.toPoint b (show Agree 0 _ _ from fun _ h => by omega)
      (by omega) (fun i _ => v₀.new_cross b i) hn (v₀.least b) ht
  intro i _
  exact ⟨_,v₀.raw_band.part _ _⟩

theorem Variation.raw_full (hn : μ+k≤q) :
    CostLow (freePrice a k) (μ+(m-1)*k) (pderiv (a-j) (core l h)) :=
  v₀.raw_cost (by have := v₀.order;omega) le_rfl

end StanleyM3.FiveDetails
