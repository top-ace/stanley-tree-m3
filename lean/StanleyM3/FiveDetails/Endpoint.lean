module
public import StanleyM3.FiveDetails.Junction

/-! At positions too close to the first varying weight only the last label can survive. -/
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
open Gamma (contraction weights)
open StanleyM3.Path (plug span)
variable {W : Fin m → R}
variable (p : Point g x y q w j)
include p

theorem Point.junction_pair (i : Fin m) (hh : Agree (j-k) (jump a j x y i) 0) :
    jump a j x y i=layer ((x i).P-(y i).P) j := by
  let W := fun t : Fin m => if t=i then (1:R) else 0
  have hw (t : Fin m) : Pure 0 (W t) := by by_cases ht : t=i <;> simp [W,Pure,ht]
  have hc (f : RTree → R) : contraction x y W f=f (y i)-f (x i) := by
    rw [contraction,sum_eq_single_of_mem i (mem_univ _)]
    · simp [W]
    exact fun t _ ht => by simp [W,ht]
  have he := p.junction hw (by
    rw [hc,Nat.add_zero,← neg_sub]
    exact hh.vanish_neg)
  rw [hc,hc] at he
  simpa only [jump,slopeAt,Path.layer_sub,neg_sub,label] using congrArg Neg.neg he

theorem Point.weighted_label (hi : 0 < i) : contraction x y (weights k x i) (label j)=0 := by
  have hx := Gamma.project_value p.toMatching g.basic.price_le p.base_cost g.theta
    (g.basic.constant (Pairing.low_degree (by simp))) i
  have hj := p.budget.trans_lt p.small
  have hq : j+(m-1-i)*k<w := by
    have := Gamma.cut_degree (k:=k) g.three hi
    have := p.order
    have := p.through
    have := g.positive
    omega
  have hy := layers_agree hx hq
  rw [contraction,Pairing.layer_sum] at hy
  refine Eq.trans (sum_congr rfl fun t _ => ?_) hy
  rw [Path.layer_product_pure _ (Gamma.weight_purity ..),ite_eq_left (by omega),Nat.add_sub_cancel,
    Path.layer_sub,Path.truncate_Q _ _ (by rw [p.right_order];exact hj),
    Path.truncate_Q _ _ (by rw [p.left_order];exact hj)]
  rfl

omit p
variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.end_jump (hs : j≤μ+k) (i : Fin m) :
    jump a j x y i=layer ((x i).P-(y i).P) j :=
  v₀.junction_pair i ((v₀.least i).mono (by omega))

theorem Variation.end_only (hs : j≤μ+k) : j=q ∧ μ=q := by
  obtain ⟨i,hi⟩ := v₀.witness
  have he := v₀.end_jump hs i
  have ht : j=q := by
    by_contra hh
    have hj : j<q := lt_of_le_of_ne v₀.through hh
    exact hi.ne (he.trans (by
      rw [← neg_sub,layer, map_neg, coeff_neg,show (wt ((y i).P-(x i).P)).coeff j=0
        from agree_zero.mp (v₀.diagP i).1 _ hj,neg_zero]))
  have hu := v₀.upper
  refine ⟨ht,?_⟩
  by_contra hh
  exact hi.2 (he ▸ layer_pure_zero (layer_pure ..) (by omega))

end StanleyM3.FiveDetails
