module
public import StanleyM3.HighCol.Complement

/-! Divisibility tests for a free mark. If a linear divisor has mark
coefficient p_k, every nonzero multiple that is still affine has nonzero
mixed dependence on p_k and the mark. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul pderiv_X_self)
variable {a k i j r ε : ℕ} {x y : RTree} {F G H : R}

theorem constant_prime {c : ℚ} (hc : c ≠ 0) (h : pderiv i F = MvPolynomial.C c) :
    Prime F := by
  have hu : IsUnit (MvPolynomial.C c⁻¹ : R) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map _
  have hd : pderiv i (MvPolynomial.C c⁻¹ * F) = 1 := by
    rw [pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, h, ← map_mul,
      inv_mul_cancel₀ hc, map_one]
  have he : Associated F (MvPolynomial.C c⁻¹ * F) :=
    ⟨hu.unit, by rw [hu.unit_spec, mul_comm]⟩
  exact he.prime_iff.mpr (linear_prime hd)

theorem affine_divisor (hf : pderiv i F ≠ 0) (hg : pderiv i (pderiv i G) = 0)
    (hd : F ∣ G) : ∃ H, G = F * H ∧ pderiv i G = pderiv i F * H := by
  by_cases hz : G = 0
  · exact ⟨0, by rw [hz, mul_zero], by rw [hz, map_zero, mul_zero]⟩
  have hd2 : derivative (derivative (M3.mark i G)) = 0 := by
    rw [← M3.mark_deriv, ← M3.mark_deriv, hg, map_zero]
  rw [derivative_eq_zero, natDegree_derivative] at hd2
  have hp : (M3.mark i F).natDegree ≠ 0 := derivative_ne_zero.mp (by
    rw [← M3.mark_deriv]
    exact (map_ne_zero_iff _ (mark_injective i)).mpr hf)
  obtain ⟨H, rfl⟩ := hd
  have hm : M3.mark i F * M3.mark i H ≠ 0 := by
    rw [← map_mul]
    exact (map_ne_zero_iff _ (mark_injective i)).mpr hz
  rw [map_mul, natDegree_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)] at hd2
  have hh : pderiv i H = 0 := by
    apply mark_injective i
    rw [M3.mark_deriv, map_zero, derivative_eq_zero]
    omega
  exact ⟨H, rfl, by rw [pderiv_mul, hh, mul_zero, add_zero]⟩

theorem same_mark (hf : pderiv i F = p k) (hg : pderiv i G = p k)
    (hi : k ≠ i) (hd : F ∣ G) : F = G := by
  have hp : p k ≠ 0 := MvPolynomial.X_ne_zero _
  obtain ⟨H, h1, h2⟩ := affine_divisor (hf.trans_ne hp)
    (by rw [hg, p, MvPolynomial.pderiv_X_of_ne hi]) hd
  rw [hf, hg] at h2
  have hh := mul_left_cancel₀ hp ((mul_one (p k)).trans h2)
  rw [h1, ← hh, mul_one]

theorem missing_mark (hf : pderiv i F = p k) (hg : pderiv i (pderiv i G) = 0)
    (hk : pderiv k (pderiv i G) = 0) (hne : G ≠ 0) : ¬ F ∣ G := by
  intro hd
  have hp : p k ≠ 0 := MvPolynomial.X_ne_zero _
  obtain ⟨H, h1, h2⟩ := affine_divisor (hf.trans_ne hp) hg hd
  rw [hf] at h2
  have hz : pderiv i G = 0 := by
    have h := fixed hk 0
    rw [h2, map_mul, subst_at, zero_mul] at h
    exact h2.trans h.symm
  have he := (mul_eq_zero.mp (h2.symm.trans hz)).resolve_left hp
  exact hne (by rw [h1, he, mul_zero])

theorem another_count (ho : x.order = y.order) (hk : k < x.order)
    (he : number x k ≠ number y k)
    (hsmall : ∀ i < k, number x i = number y i)
    (hcomp : number x (x.order-k) = number y (x.order-k)) :
    ∃ i, k < i ∧ i < x.order ∧ i ≠ x.order-k ∧ number x i ≠ number y i := by
  by_contra! hn
  have hs : ∑ i ∈ Finset.range x.order, number x i =
      ∑ i ∈ Finset.range x.order, number y i := by rw [sum_number, ho, sum_number]
  have hm : k ∈ Finset.range x.order := Finset.mem_range.mpr hk
  have ht : ∑ i ∈ (Finset.range x.order).erase k, number x i =
      ∑ i ∈ (Finset.range x.order).erase k, number y i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi', h⟩ := Finset.mem_erase.mp hi
    rcases lt_or_gt_of_ne hi' with hl | hl
    · exact hsmall i hl
    by_cases h0 : i = x.order-k
    · rwa [h0]
    exact hn i hl (Finset.mem_range.mp h) h0
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ (fun i => number y i) hm,
    ht] at hs
  exact he (add_right_cancel hs)

end StanleyM3.HighCol
