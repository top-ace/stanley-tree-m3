module
public import StanleyM3.FiveDetails.StepsDerivative

/-! When j exceeds the order of variation by at least k, the junction estimate forces the full room bound. -/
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
variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.steps (h₀ : μ+k≤j) (ht : t≤m-1) (hl : μ+(m-1-t)*k≤j)
    (hh : ∀ i,i<t → j<μ+(m-1-i)*k) (i : Fin m) :
    part (freePrice a k) (μ+(m-1)*k) (pderiv (a-j) (core l h))=
      stair a k (m-1) t (eps k j μ a x y i) := by
  have hs := g.short
  have hk := g.positive
  have hm := v₀.many
  have hw := v₀.bounded.trans_lt v₀.small
  have hj := v₀.budget.trans_lt v₀.small
  have h₁ := stair_band (v₀.eps_pure μ i) (by omega : k≤a) (by omega) hw hj ht hl hh
  rw [show m-1-1=m-2 by omega] at h₁
  refine (v₀.raw_band.part _ _).unique h₁ (by omega : 0<a-k) (by omega) ?_
  rw [stair_eval (Cross.pure_fixed (v₀.eps_pure μ i) hw) (by omega) ht]
  exact v₀.raw_value (h₀.trans v₀.through) i

theorem Variation.separation (h₀ : μ+k≤j) : μ+m*k<j := by
  by_contra hsmall
  have hm := v₀.many
  have hw := v₀.bounded
  have ha := v₀.top
  have hk := g.positive
  have hs : ∃ t,μ+(m-1-t)*k≤j := ⟨m-2,by rw [show m-1-(m-2)=1 by omega,one_mul];exact h₀⟩
  let t := Nat.find hs
  have ht : t≤m-2 := Nat.find_min' hs (by rw [show m-1-(m-2)=1 by omega,one_mul];exact h₀)
  have hl : μ+(m-1-t)*k≤j := Nat.find_spec hs
  have hh : ∀ i,i<t → j<μ+(m-1-i)*k := fun i hi => lt_of_not_ge (Nat.find_min hs hi)
  have hj : j-k+t*k≤μ+(m-1)*k := by
    by_cases h : t=0
    · rw [h,zero_mul]
      have he : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
      omega
    have h₁ := hh (t-1) (by omega)
    have h₂ : (m-1-(t-1))*k+t*k=m*k := by rw [← Nat.add_mul,show m-1-(t-1)+t=m by omega]
    have h₃ : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
    omega
  have hz := v₀.mix_zero (r:=m-1-t) (by omega) (by omega) hj
  obtain ⟨i,_⟩ := v₀.witness
  have he := stair_nonzero (N:=m-1) (t:=t)
    (Cross.pure_fixed (v₀.eps_pure μ i) (by omega : μ+(m-1)*k<a))
    (Cross.pure_fixed (v₀.eps_pure μ i) (by omega : μ+(m-1)*k<a-k))
    (by omega) (v₀.epsilon_ne i)
  apply he
  rw [← v₀.steps h₀ (by omega) hl hh i,mix,Cross.pd_part (Cross.price_a ..),
    Cross.pd_part v₀.price_z,← mix,hz,part,map_zero,coeff_zero]

theorem Variation.dichotomy : (j=q ∧ μ=q) ∨ μ+m*k<j := by
  by_cases h : μ+k≤j
  · exact Or.inr (v₀.separation h)
  exact Or.inl (v₀.end_only (by omega))

end StanleyM3.FiveDetails
