module
public import StanleyM3.FiveDetails.PowerMean

/-! Comparison of the directional power sums through the precision needed at the endpoint. -/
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

theorem trace_two (d k : ℕ) (M : Op) (x y : Fin m → RTree) :
    2*(traceWeight (remain k x) (move M x) d-traceWeight (remain k y) (move M y) d)=
      (∑ i,joint M x y i*(remain k x i^d-remain k y i^d))+
      ∑ i,change M x y i*(remain k x i^d+remain k y i^d) := by
  rw [traceWeight,traceWeight,← sum_sub_distrib,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by rw [joint,change];ring

variable (v₀ : Variation g x y q w q q)
include v₀

theorem Variation.zero_trace (hbz : b≠z) :
    Agree (w+k) (traceWeight (remain k x) (move (adj a k q x y b z) x) 0)
      (traceWeight (remain k y) (move (adj a k q x y b z) y) 0) := by
  have hh := (v₀.variations (v₀.precision hbz)).no_power
  rw [v₀.order] at hh
  rw [← agree_sub]
  simpa only [traceWeight,pow_zero,mul_one,change,sum_sub_distrib] using hh

theorem Variation.trace_low (hbz : b≠z) (d : ℕ) :
    Agree (k+1) (traceWeight (remain k y) (move (adj a k q x y b z) y) d) 0 := by
  apply agree_sum_zero
  intro i _
  exact (((v₀.improved hbz i).2.mono (show k+1≤q+2*k+1-q by omega))).vanish_left _

theorem Variation.trace_bound (hr : r+3≤m) :
    w+k+1-(m-2-(r+1))*(k+1)≤3*k+(q+r*(k+1)) ∧
    w+k+1-(m-2-(r+1))*(k+1)≤k+(q+(r+2)*k+1) := by
  have hm := v₀.many
  have hw := v₀.order
  have h₀ : (m-2-(r+1))*k+(r+2)*k=(m-1)*k := by
    rw [← Nat.add_mul,show m-2-(r+1)+(r+2)=m-1 by omega]
  rw [Nat.add_mul r 2] at h₀
  rw [Nat.mul_succ,Nat.mul_succ r,Nat.add_mul r 2]
  omega

theorem Variation.trace_compare (hbz : b≠z) (hd : d+2≤m) :
    Agree (w+k+1-(m-2-d)*(k+1)) (traceWeight (remain k x) (move (adj a k q x y b z) x) d)
      (traceWeight (remain k y) (move (adj a k q x y b z) y) d) := by
  cases d with
  | zero =>
    have hh : 0<(m-2-0)*(k+1) := Nat.mul_pos (by have := v₀.many;omega) (by omega)
    exact (v₀.zero_trace hbz).mono (by omega)
  | succ r =>
    rw [← agree_sub]
    apply Agree.cancel_smul (by decide : 2≠0)
    rw [two_smul,← two_mul,smul_zero,trace_two]
    obtain ⟨h₁,h₂⟩ := v₀.trace_bound (r:=r) (by omega)
    apply Agree.vanish_add
    · refine agree_sum_zero fun i _ => ?_
      have hh := v₀.residual hbz i
      rw [show q+3*k-q=3*k by omega] at hh
      exact (hh.vanish_mul (v₀.gap_power i r)).mono h₁
    simp only [v₀.adj_change,mul_assoc,← mul_sum]
    exact ((Pairing.weight_pure (v₀.den_pure b z)).low.vanish_mul
      (v₀.power_orthogonal (r:=r) (by omega))).mono h₂

theorem Variation.observed_low (hbz : b≠z) :
    Agree (w+k+1) (observed (adj a k q x y b z) k x y) 0 :=
  agree_sub.mpr (twisted_match (fun _ => v₀.whole_low) v₀.chord (v₀.trace_low hbz)
    (fun _ => v₀.trace_compare hbz) (by have := v₀.many;omega))

end StanleyM3.FiveDetails
