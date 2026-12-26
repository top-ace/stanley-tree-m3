module
public import StanleyM3.FiveDetails.Endpoint

/-! Vanishing of the high powers in the polynomial of first variations. -/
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

theorem Point.changed_pencil (b : Fin m) :
    pencil (slopeAt a k x) U=(pencil (nodes k x) U).comp (X+C (offset a k x b)) := by
  rw [← pencil_shift]
  exact congrArg (fun L => pencil L U) (funext fun i => p.offset_value b (p.inL i))

theorem Point.reverse_pencil (b : Fin m) :
    pencil (nodes k x) U=(pencil (slopeAt a k x) U).comp (X+C (-offset a k x b)) := by
  rw [← pencil_shift]
  have he : nodes k x = fun i => -offset a k x b+slopeAt a k x i := by
    funext i
    rw [slopeAt,p.offset_value b (p.inL i),neg_add_cancel_left];rfl
  exact congrArg (fun L => pencil L U) he

omit p
variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.pencil_low (i : ℕ) :
    Agree (μ+(m-1)*k) ((pencil (slopeAt a k x) (jump a j x y)).coeff i) 0 := by
  by_cases hi : i≤m-1
  · have hh := (v₀.top_cost (show i+(m-1-i)=m-1 by omega)).original v₀.price_le
    rw [v₀.raw_highest (by omega)] at hh
    apply Agree.cancel_smul (mul_ne_zero (Nat.factorial_ne_zero i)
      (Nat.factorial_ne_zero (m-1-i)))
    rwa [smul_zero]
  rw [coeff_eq_zero_of_natDegree_lt ((pencil_limit ..).trans_lt (lt_of_not_ge hi))]
  exact Agree.refl _ _

theorem Variation.theta_low (i : ℕ) :
    Agree (μ+(m-1)*k) (contraction x y (weights k x i) (slope (a-j))) 0 := by
  obtain ⟨b,_⟩ := v₀.witness
  have hh : Agree (μ+(m-1)*k) ((pencil (nodes k x) (jump a j x y)).coeff i) 0 := by
    rw [← coeff_zero (n:=i),v₀.reverse_pencil b]
    apply Pairing.agree_coeff
    intro t
    rw [eval_zero,eval_comp,eval_eq_sum_range]
    exact agree_sum_zero fun r _ => (v₀.pencil_low r).vanish_left _
  rw [pencil_nodes,coeff_neg,Gamma.projection_coeff] at hh
  simpa only [neg_neg] using hh.vanish_neg

theorem Variation.theta_zero (hi : 0 < i) (hj : j-k+(m-1-i)*k≤μ+(m-1)*k) :
    (pencil (nodes k x) (jump a j x y)).coeff i=0 := by
  rw [pencil_nodes,coeff_neg,Gamma.projection_coeff,
    v₀.junction (Gamma.weight_purity k x i) ((v₀.theta_low i).mono hj),v₀.weighted_label hi,neg_zero]

theorem Variation.high_zero (hr : 0<r) (hj : j-k+(m-1-r)*k≤μ+(m-1)*k) :
    (pencil (slopeAt a k x) (jump a j x y)).coeff r=0 := by
  obtain ⟨b,_⟩ := v₀.witness
  have hd : (pencil (nodes k x) (jump a j x y)).natDegree≤r-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have ht := Nat.mul_le_mul_right k (show m-1-i≤m-1-r by omega)
    exact v₀.theta_zero (by omega) (by omega)
  rw [v₀.changed_pencil b]
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_comp,natDegree_X_add_C,mul_one];omega)

theorem Variation.mix_zero (hr : 0<r) (ht : r+t=m-1)
    (hj : j-k+t*k≤μ+(m-1)*k) : mix a (a-k) r t (pderiv (a-j) (core l h))=0 := by
  rw [v₀.raw_highest ht,v₀.high_zero hr (by rwa [show m-1-r=t by omega]),smul_zero]

end StanleyM3.FiveDetails
