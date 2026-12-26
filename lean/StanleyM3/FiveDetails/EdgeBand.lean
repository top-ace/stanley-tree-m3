module
public import StanleyM3.FiveDetails.Corner

/-! The remaining degree is determined by evaluation at the root. -/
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


theorem stair_rest (hF : Pure n F) (hk : k≤a) (ht : N*k<n) (hn : n≤a) :
    Cross.Band ((N-1)*a) a (stair a k N N F-cell a k 0 N F) := by
  rw [stair,Nat.sub_self,add_sub_cancel_left]
  have hh (i) (hi : i∈range N) : Cross.Band ((N-1)*a) a (cell a k (N-1-i) i F) := by
    have hv := mem_range.mp hi
    have hh := Nat.mul_le_mul_right k hv.le
    exact Cross.Band.of_pure (cell_weight hF hk (show N-1-i+i=N-1 by omega))
      (by omega) (by omega)
  exact ⟨agree_sum_zero (fun i hi => (hh i hi).1),by
    rw [map_sum];exact natDegree_sum_le_of_forall_le _ _ fun i hi => (hh i hi).2⟩

theorem paid_cell (hF : Pure n F) (hx : pderiv a F=0) (hz : pderiv (a-k) F=0)
    (hs : freePrice a k (a-k)=0) (N : ℕ) :
    part (freePrice a k) n (cell a k 0 N F)=cell a k 0 N F := by
  have he : cost (freePrice a k) F=C F*X^n := (Cross.price_inactive hx hz 0).trans hF
  rw [part,cell,pow_zero,mul_one,map_mul,he,map_pow,cost_p,hs,pow_zero,mul_one,
    ← map_pow,coeff_mul_C,coeff_C_mul_X_pow,ite_eq_left rfl]

variable (v₀ : Variation g x y q w q q)
include v₀

theorem Variation.end_rest (b z : Fin m) :
    Cross.Band ((m-2)*a) a (part (freePrice a k) (w+k) (adj a k q x y b z (core l h))-
      cell a k 0 (m-1) (den k x b z*eps k q q a x y b)) := by
  have ht := v₀.top
  have hs := g.short
  have hm := v₀.many
  have hw := v₀.order
  have hk := v₀.above
  have hv : (m-2)*a+a=(m-1)*a := by rw [← Nat.succ_mul,show (m-2).succ=m-1 by omega]
  have he := cell_weight (v₀.end_pure b z) (by omega : k≤a) (show 0+(m-1)=m-1 by omega)
  have hh := ((Pairing.weight_pure he).low.mono
    (show (m-2)*a+1≤w+k+(m-1)*a-(m-1)*k by omega))
  have hl := (v₀.adj_lower b z).sub hh
  rw [sub_zero,← show m-1-1=m-2 by omega] at hl
  have h₀ := Cross.controlled_band g.pos g.positive (v₀.end_mark b z) (d:=0)
    (by rw [Nat.add_zero];exact hl) (by omega : w+k≤0+a)
  rwa [Nat.add_zero,show m-1-1=m-2 by omega,subcost,
    paid_cell (v₀.end_pure b z) (v₀.end_fixed b z).1 (v₀.end_fixed b z).2 v₀.price_z] at h₀

theorem Variation.edge_formula (hbz : b≠z) :
    part (freePrice a k) (w+k) (adj a k q x y b z (core l h))=
      stair a k (m-1) (m-1) (den k x b z*eps k q q a x y b) := by
  have hk := g.positive
  have hs := g.short
  have hw := v₀.order
  have hh := v₀.top
  have ht := v₀.above
  have hc := stair_rest (v₀.end_pure b z) (by omega : k≤a)
    (by omega : (m-1)*k<w+k) hh.le
  rw [show m-1-1=m-2 by omega] at hc
  have he := v₀.corrected_value hbz b
  rw [markValue,v₀.order] at he
  exact sub_left_inj.mp ((v₀.end_rest b z).unique hc (by omega : 0<a-k) (by omega) (by
    rw [map_sub,map_sub,he,stair_eval (v₀.end_fixed b z).1 (by omega) le_rfl];ring))

end StanleyM3.FiveDetails
