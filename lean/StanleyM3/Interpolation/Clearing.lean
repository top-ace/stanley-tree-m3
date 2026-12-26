module
public import StanleyM3.Interpolation.Triangular
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.Integral
@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {F : Type*} [Field F]
variable {x d : Fin m → PowerSeries F} {H P Q : (PowerSeries F)[X]} {a : F}

abbrev t (F : Type*) [Field F] : PowerSeries F := PowerSeries.X
abbrev red (F : Type*) [Field F] := PowerSeries.constantCoeff (R:=F)
abbrev inc (F : Type*) [Field F] := algebraMap (PowerSeries F) (LaurentSeries F)

theorem inc_injective : Function.Injective (inc F) :=
  IsFractionRing.injective _ _

theorem inc_polynomial : Function.Injective (Polynomial.map (inc F)) :=
  Polynomial.map_injective _ inc_injective

theorem t_nonzero : t F ≠ 0 := PowerSeries.X_ne_zero

theorem t_inc_nonzero : inc F (t F) ≠ 0 :=
  (map_ne_zero_iff _ inc_injective).mpr t_nonzero

@[simp] theorem red_t : red F (t F) = 0 := PowerSeries.constantCoeff_X

theorem red_zero (P : (PowerSeries F)[X]) :
    P.map (red F) = 0 ↔ C (t F) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    rw [PowerSeries.X_dvd_iff,← coeff_map (red F),h,coeff_zero]
  intro h
  ext i
  rw [coeff_map,coeff_zero]
  exact PowerSeries.X_dvd_iff.mp (h i)



theorem can_clear (p : (LaurentSeries F)[X]) :
    ∃ n : ℕ, ∃ P : (PowerSeries F)[X], P.map (inc F) = C (inc F (t F)^n) * p := by
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec (Submonoid.powers (t F)) p
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff ..).mp hb
  rw [Algebra.smul_def,Polynomial.algebraMap_apply,map_pow] at h
  exact ⟨n,_,h⟩

theorem minimally_clear (p : (LaurentSeries F)[X]) :
    ∃ n : ℕ, ∃ P : (PowerSeries F)[X], P.map (inc F) = C (inc F (t F)^n) * p ∧
      P.natDegree = p.natDegree ∧ (0 < n → P.map (red F) ≠ 0) := by
  have hex := can_clear p
  obtain ⟨P,hP⟩ := Nat.find_spec hex
  refine ⟨_,P,hP,?_,?_⟩
  · rw [← natDegree_map_eq_of_injective inc_injective P,hP,natDegree_C_mul (pow_ne_zero _ t_inc_nonzero)]
  intro hn he
  obtain ⟨Q,hQ⟩ := (red_zero P).mp he
  refine Nat.find_min hex (Nat.sub_lt hn (by decide : 0 < 1)) ⟨Q,?_⟩
  rw [hQ,Polynomial.map_mul,map_C] at hP
  apply mul_left_cancel₀ (C_ne_zero.mpr t_inc_nonzero)
  rw [hP,← mul_assoc,← map_mul,← pow_succ',Nat.sub_add_cancel hn]

end StanleyM3.Interpolation
