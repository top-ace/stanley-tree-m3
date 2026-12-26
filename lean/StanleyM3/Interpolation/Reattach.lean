module
public import StanleyM3.Interpolation.Jet

@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {F : Type*} [Field F]
variable {x d : Fin m → PowerSeries F} {H P Q : (PowerSeries F)[X]} {a : F}

variable {Z₁ Z₂ B₁ B₂ d₁ d₂ : PowerSeries F} {J₁ J₂ : F[X]} {σ ρ e : ℕ}

theorem vanishing_short {J : F[X]} (hJ : J.natDegree<n)
    (h : t F^n ∣ (J : PowerSeries F)) : J=0 := by
  ext i
  rw [coeff_zero]
  by_cases hi : i<n
  · rw [← Polynomial.coeff_coe];exact PowerSeries.X_pow_dvd_iff.mp h i hi
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem opposite_sum (hb : t F^(ρ+1) ∣ B₁-B₂) (hd : t F^(ρ+1) ∣ d₁+d₂)
    (hu : t F^(σ+(ρ+1)) ∣ Z₁*J₁-t F^σ*(d₁*B₁))
    (hv : t F^(σ+(ρ+1)) ∣ Z₂*J₂-t F^σ*(d₂*B₂)) :
    t F^(σ+(ρ+1)) ∣ Z₁*J₁+Z₂*J₂ := by
  have ht : t F^(ρ+1) ∣ d₁*B₁+d₂*B₂ := by
    rw [show d₁*B₁+d₂*B₂=(d₁+d₂)*B₂+d₁*(B₁-B₂) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right hb _)
  have hs := dvd_add hu hv
  rw [sub_add_sub_comm,← mul_add] at hs
  rw [pow_add] at hs ⊢
  simpa only [sub_add_cancel] using dvd_add hs (mul_dvd_mul (dvd_refl (t F^σ)) ht)

theorem small_pair {Z₁ Z₂ : PowerSeries F} (hz : IsUnit Z₂) (hr : t F^ρ ∣ Z₁-Z₂)
    (hj : t F^σ ∣ (J₁ : PowerSeries F))
    (hs : t F^(σ+(ρ+1)) ∣ Z₁*J₁+Z₂*J₂) (he : e ≤ ρ)
    (h₁ : J₁.natDegree < e) (h₂ : J₂.natDegree < e) : J₁+J₂=0 := by
  have hd : t F^(σ+ρ) ∣ Z₁*J₁+Z₂*J₂ := dvd_trans (pow_dvd_pow _ (by omega)) hs
  have hw : t F^(σ+ρ) ∣ (Z₁-Z₂)*J₁ := by
    rw [add_comm,pow_add];exact mul_dvd_mul hr hj
  have hh := dvd_sub hd hw
  rw [show Z₁*(J₁:PowerSeries F)+Z₂*J₂-(Z₁-Z₂)*J₁=Z₂*((J₁:PowerSeries F)+J₂) by ring,
    hz.dvd_mul_left] at hh
  apply vanishing_short (n:=σ+ρ) ((natDegree_add_le ..).trans_lt (by omega))
  simpa using hh


/-- Lemma on reattaching opposite differences. The two congruences have
been multiplied by t^σ, so no division of a zero polynomial occurs. -/
theorem opprejoin (hz : IsUnit Z₂) (hr : t F^ρ ∣ Z₁-Z₂)
    (hr' : ¬t F^(ρ+1) ∣ Z₁-Z₂)
    (hj : t F^σ ∣ (J₁ : PowerSeries F)) (he : e ≤ ρ)
    (h₁ : J₁.natDegree < e) (h₂ : J₂.natDegree < e)
    (hb₁ : IsUnit B₁) (hd₁ : red F d₁ ≠ 0)
    (hb : t F^(ρ+1) ∣ B₁-B₂) (hd : t F^(ρ+1) ∣ d₁+d₂)
    (hu : t F^(σ+(ρ+1)) ∣ Z₁*J₁-t F^σ*(d₁*B₁))
    (hv : t F^(σ+(ρ+1)) ∣ Z₂*J₂-t F^σ*(d₂*B₂)) : False := by
  have hs := opposite_sum hb hd hu hv
  have hJ := small_pair hz hr hj hs he h₁ h₂
  obtain ⟨p,hp⟩ := hj
  have hunit : IsUnit p := by
    rw [hp,mul_left_comm,← mul_sub,pow_add] at hu
    have ht := (mul_dvd_mul_iff_left (pow_ne_zero σ t_nonzero)).mp hu
    have hl := PowerSeries.X_dvd_iff.mp (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero ρ)) ht)
    rw [map_sub,map_mul,map_mul,sub_eq_zero] at hl
    have hh := (PowerSeries.isUnit_iff_constantCoeff.mp hb₁).ne_zero
    exact PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (hl.trans_ne (mul_ne_zero hd₁ hh))))
  rw [eq_neg_of_add_eq_zero_right hJ] at hs
  rw [Polynomial.coe_neg,mul_neg,← sub_eq_add_neg,← sub_mul,hp,mul_left_comm,pow_add] at hs
  exact hr' (hunit.dvd_mul_right.mp ((mul_dvd_mul_iff_left (pow_ne_zero σ t_nonzero)).mp hs))

end StanleyM3.Interpolation
