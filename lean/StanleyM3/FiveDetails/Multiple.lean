module
public import StanleyM3.FiveDetails.LeadingRatio

/-! The divisibility at X = −1, z = y − 1 follows in stronger form after the room estimate. -/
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


def atMinusOne (a k : ℕ) (T : R) :=
  subst (a-k) (StanleyM3.p (a-k)-1) (subst a (-1) T)

theorem top_eval (hx : pderiv a F=0) (ha : a-k≠a) (N : ℕ) :
    subst a (-1) (homogeneousTop a k N F)=(1+StanleyM3.p (a-k))^N*F := by
  rw [homogeneousTop,map_mul,map_pow,map_sub,subst_at,subst_ne _ ha,HighCol.fixed hx,
    sub_neg_eq_add,add_comm]

theorem top_tangent (hx : pderiv a F=0) (hz : pderiv (a-k) F=0)
    (ha : a-k≠a) (N : ℕ) :
    atMinusOne a k (pderiv a (homogeneousTop a k N F))=
      StanleyM3.p (a-k)^(N-1)*(-(N:R)*F) := by
  rw [homogeneousTop,pderiv_mul,hx,mul_zero,add_zero,MvPolynomial.pderiv_pow,map_sub,
    show pderiv a (StanleyM3.p (a-k))=0 from pderiv_X_of_ne ha,
    show pderiv a (StanleyM3.p a)=1 from pderiv_X_self ..]
  simp only [atMinusOne,map_mul,map_natCast,map_pow,map_sub,subst_at,subst_ne _ ha,
    map_zero,map_one,map_neg,HighCol.fixed hx,HighCol.fixed hz]
  ring

variable (v₀ : Variation g x y q w j μ)
include v₀

/-- Explicit form of the entire leading polynomial. The second conclusion
implies the power N−2 of the original multiple condition. -/
theorem Variation.multiple (hbz : b≠z) :
    ∃ T ε : R, ε≠0 ∧ pderiv a ε=0 ∧ pderiv (a-k) ε=0 ∧
      (direction a k j x y b z).coeff (μ+(m-1)*k)=emb T ∧
      T=homogeneousTop a k (m-1) ε ∧
      subst a (-1) T=(1+StanleyM3.p (a-k))^(m-1)*ε ∧
      StanleyM3.p (a-k)^(m-1-1) ∣ atMinusOne a k (pderiv a T) ∧
      StanleyM3.p (a-k)^(m-1-2) ∣ atMinusOne a k (pderiv a T) := by
  have ha : a-k≠a := by have := g.short;have := g.positive;omega
  obtain ⟨hx,hz⟩ := v₀.fixed_eps b
  have hh : StanleyM3.p (a-k)^(m-1-1) ∣
      atMinusOne a k (pderiv a (homogeneousTop a k (m-1) (eps k j μ a x y b))) := by
    rw [top_tangent hx hz ha];exact dvd_mul_right ..
  exact ⟨_,_,v₀.epsilon_ne b,hx,hz,v₀.shape hbz b,rfl,top_eval hx ha _,hh,
    (pow_dvd_pow _ (by omega : m-1-2≤m-1-1)).trans hh⟩

end StanleyM3.FiveDetails
