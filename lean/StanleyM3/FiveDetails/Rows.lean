module
public import StanleyM3.FiveDetails.Trace

/-! Vanishing at two indices and recovery of all paired rows. -/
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
open Cross (Tilt deltaQ)
def Small (r : ℕ) (M : Op) (x y : Fin m → RTree) :=
  ∀ i,Agree r (move M x i) 0 ∧ Agree r (move M y i) 0

theorem Small.of_both (hh : ∀ i,Agree r (change M x y i) 0)
    (ht : ∀ i,Agree r (joint M x y i) 0) : Small r M x y := by
  intro i
  constructor
  · apply Agree.cancel_smul (by decide : 2≠0)
    rw [two_smul,smul_zero,show move M x i+move M x i=joint M x y i+change M x y i by
      unfold joint change;ring]
    exact (ht i).vanish_add (hh i)
  apply Agree.cancel_smul (by decide : 2≠0)
  rw [two_smul,smul_zero,show move M y i+move M y i=joint M x y i-change M x y i by
    unfold joint change;ring]
  simpa using (ht i).sub (hh i)

theorem Small.cross (hS : Small r M x y) (i t : Fin m) :
    Agree r (move M x i-move M y t) 0 := by
  simpa using ((hS i).1.sub (hS t).2)

variable (p : Point g x y q w j)
include p

theorem Point.translate (hu : Dual n (slopeAt a k x) U) : Dual n (nodes k x) U := by
  obtain ⟨B,hB⟩ := g.common_slope
  have he (i : Fin m) : nodes k x i=slopeAt a k x i-B := by
    rw [slopeAt,hB _ (p.inL i),add_sub_cancel_left];rfl
  have h₀ (t : ℕ) : Dual n (slopeAt a k x) (fun i => U i*nodes k x i^t) := by
    induction t with
    | zero => simpa
    | succ t ih =>
      simp_rw [pow_succ,← mul_assoc]
      convert ih.linear_mul B using 1
      exact funext fun i => by rw [he]
  exact fun t => (h₀ t).no_power

theorem Point.two_zero (hM : Tilt a k w n r l h M) (hb : joint M x y b=0)
    (hz : joint M x y z=0) (hbz : b≠z) (hd : d+w≤n+2*k) (i : Fin m) :
    Agree d (joint M x y i) 0 := by
  by_cases hib : i=b
  · rw [hib,hb];exact Agree.refl _ _
  by_cases hiz : i=z
  · rw [hiz,hz];exact Agree.refl _ _
  let S := ((univ.erase i).erase b).erase z
  have hv := Cross.finset_starts S (f:=fun t => slopeAt a k x i - slopeAt a k x t)
    (d:=fun _ => k) (fun t ht => p.slope_start
      (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase ht))).1.symm)
  have h₁ := (p.mean_dual hM).project (b:=b) (t:=z) (i:=i)
    (by rw [hb,mul_zero]) (by rw [hz,mul_zero])
  have hh : d+(q+∑ _ ∈ S,k) ≤ n := by
    have h₂ : q+∑ _ ∈ univ.erase i,k=w := by simpa using p.order
    rw [← sum_erase_add _ _ (mem_erase.mpr ⟨Ne.symm hib,mem_univ _⟩ : b ∈ univ.erase i),
      ← sum_erase_add _ _ (mem_erase.mpr ⟨hbz.symm,mem_erase.mpr
        ⟨Ne.symm hiz,mem_univ _⟩⟩ : z ∈ (univ.erase i).erase b)] at h₂
    unfold S
    omega
  apply Cross.cancel_weight ((p.diagonal i).mul hv)
  rw [← mul_assoc,mul_comm (joint M x y i)]
  exact h₁.mono hh

theorem Motion.tilt (d₀ : Motion a k l h M) (hn : n≤w+r)
    (hh : CostLow (freePrice a k) n (M (core l h))) (hs : Small r M x y) :
    Tilt a k w n r l h M := by
  refine ⟨d₀.toAction,hn,hh,?_,d₀.fixed⟩
  intro t ht
  refine Cross.cost_inactive (d₀.constant p ht).1 (d₀.constant p ht).2 ?_
  obtain ⟨i,hi|hi⟩ := p.all ht
  · rw [← hi];exact (hs i).1
  rw [← hi];exact (hs i).2

end StanleyM3.FiveDetails
