module
public import StanleyM3.FiveDetails.Project

/-! Upper degree and precision for the full top row, including when the two orders differ by less than k. -/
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


theorem repeat_bound (hF : (wt F).natDegree ≤ n) (a r : ℕ) :
    (wt (pd a r F)).natDegree ≤ n-r*a := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pd_succ,Nat.succ_mul,← Nat.sub_sub]
    exact pd_bound ih _

theorem mix_bound (hF : (wt F).natDegree ≤ n) (a k r t : ℕ) :
    (wt (mix a (a-k) r t F)).natDegree ≤ n-r*a-t*(a-k) :=
  repeat_bound (repeat_bound hF _ _) _ _

theorem mix_cost {D : ℕ → ℕ} (ha : D a=0) (hz : D (a-k)=0) (hh : CostLow D n F) (r t : ℕ) :
    CostLow D n (mix a (a-k) r t F) :=
  Cross.zero_cost_pd hz (Cross.zero_cost_pd ha hh r) t

theorem pencil_limit (L U : Fin m → R) : (pencil L U).natDegree ≤ m-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine (natDegree_prod_le ..).trans ?_
  simp

variable (p : Point g x y q w j)
include p

theorem Point.raw_limit (hn : r+t=m-1) :
    (wt (mix a (a-k) r t (pderiv (a-j) (core l h)))).natDegree ≤ j+t*k := by
  refine (mix_bound p.raw_band.2 _ _ _ _).trans ?_
  have hk := g.short
  have hm := p.many
  have he : (m-2)*a+a=(m-1)*a := by rw [← Nat.succ_mul,show (m-2).succ=m-1 by omega]
  have hz : t*(a-k)+t*k=t*a := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have ht : r*a+t*a=(m-1)*a := by rw [← Nat.add_mul,hn]
  omega

theorem Point.discr_low (i : Fin m) :
    CostLow (freePrice a k) ((m-1)*k) (Gamma.discr x k i) := by
  have hs : ∀ t ∈ univ.erase i,CostLow (freePrice a k) k (nodes k x t-nodes k x i) := by
    intro t ht
    rw [← p.node_diff]
    have he := p.zder.constant p (p.inL i)
    have hh := p.zder.constant p (p.inL t)
    exact Cross.cost_inactive (by rw [map_sub,show pderiv a (slopeAt a k x t)=0 from hh.1,
      show pderiv a (slopeAt a k x i)=0 from he.1,sub_self])
      (by rw [map_sub,show pderiv (a-k) (slopeAt a k x t)=0 from hh.2,
      show pderiv (a-k) (slopeAt a k x i)=0 from he.2,sub_self])
      (p.slope_start (mem_erase.mp ht).1).1
  have h₀ := Cross.cost_prod (v:=fun _ => k) hs
  rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,smul_eq_mul] at h₀
  exact h₀

omit p
variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.short_vanish (hs : q<μ+k) (hr : 0<r) :
    (pencil (slopeAt a k x) (jump a j x y)).coeff r=0 := by
  by_cases he : r≤m-1
  · let t := m-1-r
    have hn : r+t=m-1 := by omega
    have hc : t*k+k≤(m-1)*k := by rw [← Nat.succ_mul];exact Nat.mul_le_mul_right k (by omega)
    have hw := v₀.order
    have hk := g.positive
    have hj := v₀.through
    have h₀ := v₀.raw_cost (n:=w-k+1) (by omega) (by omega)
    have h₁ := ((mix_cost (Cross.price_a ..) v₀.price_z h₀ r t).original v₀.price_le).eq_of_bound
      ((v₀.raw_limit hn).trans_lt (by omega)) (by simp)
    rw [v₀.raw_highest hn,nsmul_eq_mul] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (Nat.cast_ne_zero.mpr
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))
  exact coeff_eq_zero_of_natDegree_lt ((pencil_limit ..).trans_lt (lt_of_not_ge he))

theorem Variation.top_cost (hn : r+t=m-1) :
    CostLow (freePrice a k) (μ+(m-1)*k) (mix a (a-k) r t (pderiv (a-j) (core l h))) := by
  by_cases hs : μ+k≤q
  · exact mix_cost (Cross.price_a ..) v₀.price_z (v₀.raw_full hs) _ _
  rw [v₀.raw_highest hn,nsmul_eq_mul]
  by_cases hr : 0<r
  · rw [v₀.short_vanish (by omega) hr,mul_zero]
    exact Cross.low_zero _ _
  have he : pencil (slopeAt a k x) (jump a j x y) =
      C ((pencil (slopeAt a k x) (jump a j x y)).coeff 0) := by
    ext i : 2
    by_cases hi : i=0
    · rw [hi,coeff_C_zero]
    rw [coeff_C,ite_eq_right hi,v₀.short_vanish (by omega) (by omega)]
  obtain ⟨i,_⟩ := v₀.witness
  have hc := congrArg (eval (-slopeAt a k x i)) he
  rw [v₀.pencil_at,eval_C] at hc
  rw [show r=0 by omega,← hc]
  have hh := v₀.new.difference v₀.toPoint i i (v₀.least i)
  exact (hh.mul (v₀.discr_low i)).left _

end StanleyM3.FiveDetails
