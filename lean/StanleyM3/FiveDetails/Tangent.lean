module
public import StanleyM3.FiveDetails.EdgeBand

/-! The tangent of the endpoint lift is nonzero at x = 0 and z = −1. -/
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


def sample (a k : ℕ) (A : R) := (subst a A).comp (subst (a-k) (-1))

theorem sample_apply (a k : ℕ) (A F : R) :
    sample a k A F=subst a A (subst (a-k) (-1) F) := rfl

theorem sample_fixed (hx : pderiv a F=0) (hz : pderiv (a-k) F=0) (A : R) :
    sample a k A F=F := by rw [sample_apply,HighCol.fixed hz,HighCol.fixed hx]

theorem sample_a (ha : a-k≠a) (A : R) : sample a k A (StanleyM3.p a)=A := by
  rw [sample_apply,subst_ne _ ha.symm,subst_at]

theorem sample_z (a k : ℕ) (A : R) : sample a k A (StanleyM3.p (a-k)) = -1 := by
  rw [sample_apply,subst_at,map_neg,map_one]

theorem cell_x (hx : pderiv a F=0) (hz : pderiv (a-k) F=0) (ha : a-k≠a) (r t : ℕ) :
    sample a k 0 (pderiv a (cell a k r t F))=if r=1 then -F*(-1:R)^t else 0 := by
  rw [cell,pderiv_mul,p_free ha,mul_zero,add_zero,pderiv_mul,hx,zero_mul,zero_add]
  by_cases hr : r=0
  · rw [hr,pow_zero,MvPolynomial.pderiv_one];simp
  rw [MvPolynomial.pderiv_pow,map_neg,show pderiv a (StanleyM3.p a)=1 from
    pderiv_X_self ..,map_mul,map_mul,sample_fixed hx hz,map_mul,map_mul,map_natCast,map_pow,
    map_neg,sample_a ha,neg_zero,map_neg,map_one,map_pow,sample_z]
  by_cases ht : r=1
  · simp [ht]
  rw [zero_pow (by omega : r-1≠0),ite_eq_right ht];ring

theorem stair_x (hx : pderiv a F=0) (hz : pderiv (a-k) F=0)
    (ha : a-k≠a) (hm : 2≤N) (hf : F≠0) :
    sample a k 0 (pderiv a (stair a k N N F))≠0 := by
  rw [stair,map_add,map_add,cell_x hx hz ha,Nat.sub_self,ite_eq_right (by decide : 0≠1),
    zero_add,map_sum,map_sum,sum_eq_single_of_mem (N-2) (mem_range.mpr (by omega))]
  · rw [cell_x hx hz ha,ite_eq_left (by omega)]
    exact mul_ne_zero (neg_ne_zero.mpr hf) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro i _ hi
  rw [cell_x hx hz ha,ite_eq_right (by omega)]

variable (v₀ : Variation g x y q w q q)
include v₀

theorem Variation.tangent (hbz : b≠z) :
    sample a k 0 (part (freePrice a k) (w+k)
      (pderiv a (adj a k q x y b z (core l h))))≠0 := by
  have hm := v₀.many
  have hk := g.positive
  have hs := g.short
  rw [← Cross.zero_part (Cross.price_a ..),v₀.edge_formula hbz]
  exact stair_x (v₀.end_fixed b z).1 (v₀.end_fixed b z).2 (by omega) (by omega)
    (mul_ne_zero (v₀.den_ne hbz) (v₀.epsilon_ne b))

end StanleyM3.FiveDetails
