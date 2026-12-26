module
public import StanleyM3.Details.ReflectRing
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! ## Reflection of three rows modulo t^ℓ

All column entries and the proportionality scalars are formal power
series. The elimination in the quotient ring avoids any extension of
the coefficient field. Only characteristic different from two is needed. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Details
open PowerSeries

variable {K ι : Type*} [Field K] {P Q : ι → Fin 3 → K⟦X⟧}
variable {ℓ : ℕ} {U V : ι} {i : Fin 3}

namespace Reflection

structure SameMoments (ℓ : ℕ) (P Q : ι → Fin 3 → K⟦X⟧) : Prop where
  first : ∀ Z, X^ℓ ∣ (∑ b, P Z b) - ∑ b, Q Z b
  second : ∀ Z W, X^ℓ ∣ (∑ b, P Z b * P W b) - ∑ b, Q Z b * Q W b

def mean (P Q : ι → Fin 3 → K⟦X⟧) (Z : ι) (b : Fin 3) :=
  C ((2:K)⁻¹) * (P Z b + Q Z b)

theorem SameMoments.laws (h : SameMoments ℓ P Q) {A : Type*} [CommRing A]
    (π : K⟦X⟧ →+* A) (hp : π (X^ℓ) = 0) :
    Laws (fun Z b => π (diff P Q Z b)) (fun Z b => π (total P Q Z b)) := by
  have hm {f g : K⟦X⟧} (he : X^ℓ ∣ f-g) : π f = π g := by
    have ht := map_dvd π he
    rw [hp,map_sub,zero_dvd_iff,sub_eq_zero] at ht
    exact ht
  exact map_moments π (fun Z => hm (h.first Z)) (fun Z W => hm (h.second Z W))

theorem SameMoments.separates [NeZero (2:K)] (h : SameMoments ℓ P Q) (hl : 0 < ℓ)
    (hu : constantCoeff (diff P Q U i) ≠ 0)
    (hv : ∀ b, constantCoeff (P V b) = constantCoeff (Q V b))
    (hc : ∃ r s, constantCoeff (P V r) ≠ constantCoeff (P V s)) :
    Separates i (remove (diff P Q) (total P Q) U V i) := by
  have h₀ : constantCoeff (X^ℓ : K⟦X⟧) = 0 := by
    rw [map_pow,constantCoeff_X,zero_pow hl.ne']
  have ht : ∃ r s, constantCoeff (total P Q V r) ≠ constantCoeff (total P Q V s) := by
    obtain ⟨r,s,hrs⟩ := hc
    refine ⟨r,s,?_⟩
    rw [total,total,map_add,map_add,← hv,← hv,← two_mul,← two_mul]
    exact fun he => hrs (mul_left_cancel₀ (NeZero.ne (2:K)) he)
  have hz (b) : constantCoeff (diff P Q V b) = 0 := by
    rw [diff,map_sub,hv,sub_self]
  intro j k hij hik hjk
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,map_sub,map_remove,map_remove]
  exact residue_ne (h.laws constantCoeff h₀) hu hz ht hij hik hjk

theorem separates_map {A : Type*} [CommRing A] (π : K⟦X⟧ →+* A)
    (hs : Separates i (remove (diff P Q) (total P Q) U V i)) :
    Separates i (remove (fun Z b => π (diff P Q Z b)) (fun Z b => π (total P Q Z b))
      U V i) := by
  intro j k hij hik hjk
  simpa only [map_sub,map_remove] using (hs j k hij hik hjk).map π

def modulus (K : Type*) [Field K] (ℓ : ℕ) : Ideal K⟦X⟧ := Ideal.span {X^ℓ}

theorem SameMoments.projected (h : SameMoments ℓ P Q)
    (hs : Separates i (remove (diff P Q) (total P Q) U V i))
    (hu : IsUnit (diff P Q U i)) {y : K⟦X⟧} (hy : y * diff P Q U i = 1) (Z : ι) :
    (∀ b, X^ℓ ∣ diff P Q Z b - y * diff P Q Z i * diff P Q U b) ∧
    X^ℓ ∣ ∑ b, diff P Q U b * mean P Q Z b := by
  let π := Ideal.Quotient.mk (modulus K ℓ)
  have hp : π (X^ℓ) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have hm := h.laws π hp
  have hr := separates_map π hs
  have back {f : K⟦X⟧} (hf : π f = 0) : X^ℓ ∣ f :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf)
  constructor
  · intro b
    apply back
    rw [map_sub,sub_eq_zero,map_mul,map_mul,mul_assoc,← hm.proportional hr Z b,
      ← mul_assoc,← map_mul,hy,map_one,one_mul]
  apply back
  have he := hm.orthogonal hr (hu.map π) Z
  have ht : (∑ b, diff P Q U b * mean P Q Z b) =
      C ((2:K)⁻¹) * ∑ b, diff P Q U b * total P Q Z b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [mean,total,mul_left_comm]
  rw [ht,map_mul,map_sum]
  simp only [map_mul]
  exact mul_eq_zero_of_right _ he

end Reflection
open Reflection

/-- Three-row reflection. For each column the entire paired difference
is a regular multiple of D. Every paired mean and the constant column
are orthogonal to D at the given precision. -/
theorem rowreflection [NeZero (2:K)] (h : SameMoments ℓ P Q)
    (hv : ∀ b, constantCoeff (P V b) = constantCoeff (Q V b))
    (hc : ∃ r s, constantCoeff (P V r) ≠ constantCoeff (P V s))
    (hu : ∃ i, constantCoeff (diff P Q U i) ≠ 0) :
    (X^ℓ ∣ ∑ b, diff P Q U b) ∧
    ∃ scalar : ι → K⟦X⟧, ∀ Z,
      (∀ b, X^ℓ ∣ diff P Q Z b - scalar Z * diff P Q U b) ∧
      X^ℓ ∣ ∑ b, diff P Q U b * mean P Q Z b := by
  refine ⟨by simpa only [diff,Finset.sum_sub_distrib] using h.first U,?_⟩
  obtain ⟨i,hi⟩ := hu
  have hd := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hi)
  obtain ⟨y,hy⟩ := hd.exists_left_inv
  refine ⟨fun Z => y * diff P Q Z i,fun Z => ?_⟩
  rcases ℓ.eq_zero_or_pos with rfl|hl
  · simp
  exact h.projected (h.separates hl hi hv hc) hd hy Z

end StanleyM3.Details
