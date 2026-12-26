module
public import StanleyM3.Cross.Stage
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.PowerSeries.Inverse
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path Finset
open scoped Classical
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
variable {a m s c k w H J n d e δ σ α β b j r q K : ℕ} {l h u v : Multiset RTree}
abbrev ΦRing := PowerSeries (RatFunc ℚ)
abbrev ΦVector := Fin 3 → ΦRing
abbrev varT : ΦRing := PowerSeries.X
def geometricSeries : Series →+* ΦRing :=
  Polynomial.coeToPowerSeries.ringHom.comp
    (mapRingHom (algebraMap ℚ[X] (RatFunc ℚ)))

def seriesVec (A : TripleSeries) : ΦVector := fun i => geometricSeries (A i)

def recordFunctional (F : TripleSeries) (σ : ℕ) : ΦVector →ₗ[ΦRing] ΦRing where
  toFun A := ∑ i,geometricSeries (F i /ₘ X^σ) * A i
  map_add' A B := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' t A := by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum,
      mul_left_comm t]

variable {A B : Series} {F Y : TripleSeries}

theorem geometric_coeff (A : Series) (j : ℕ) :
    PowerSeries.coeff j (geometricSeries A) = algebraMap ℚ[X] (RatFunc ℚ) (A.coeff j) := by
  rw [geometricSeries,RingHom.comp_apply,Polynomial.coeToPowerSeries.ringHom_apply,coeff_coe]
  exact coeff_map _ _

theorem geometric_divides : varT^n ∣ geometricSeries A ↔ X^n ∣ A := by
  rw [PowerSeries.X_pow_dvd_iff,X_pow_dvd_iff]
  simp only [geometric_coeff,map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]

theorem geometric_unit (ha : A.coeff 0=1) :
    PowerSeries.constantCoeff (geometricSeries A)=1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,geometric_coeff,ha,map_one]

theorem geometric_weight (hf : X^σ ∣ A) :
    varT^σ * geometricSeries (A /ₘ X^σ) = geometricSeries A := by
  obtain ⟨C,hC⟩ := hf
  rw [hC,mul_divByMonic_cancel_left _ (monic_X_pow _),map_mul,map_pow]
  have hx : geometricSeries X=varT := by
    change ↑((X : Series).map (algebraMap ℚ[X] (RatFunc ℚ))) = (PowerSeries.X:ΦRing)
    rw [Polynomial.map_X,Polynomial.coe_X]
  rw [hx]

theorem phi_weight (hf : Low3 σ F) (L : ΦVector) :
    varT^σ*recordFunctional F σ L=∑ i,geometricSeries (F i)* L i := by
  change varT^σ*(∑ i,geometricSeries (F i /ₘ X^σ) * L i) = _
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_assoc,geometric_weight (hf i)]

theorem phi_vector (hf : Low3 σ F) (Y : TripleSeries) :
    varT^σ * recordFunctional F σ (seriesVec Y) = geometricSeries (dot3 F Y) := by
  simp only [phi_weight hf,dot3,map_sum,map_mul,seriesVec]

theorem phi_low (hf : Low3 σ F) :
    varT^n ∣ recordFunctional F σ (seriesVec Y) ↔ X^(σ+n) ∣ dot3 F Y := by
  rw [← geometric_divides,← phi_vector hf,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ PowerSeries.X_ne_zero)]

theorem phi_hit (hf : Low3 σ F) (h : Hit (σ+n) (dot3 F Y)) :
    varT^n ∣ recordFunctional F σ (seriesVec Y) ∧ PowerSeries.coeff n (recordFunctional F σ (seriesVec Y)) ≠ 0 := by
  refine ⟨(phi_low hf).mpr h.1,?_⟩
  have ht := congrArg (PowerSeries.coeff (n+σ)) (phi_vector hf Y)
  rw [PowerSeries.coeff_X_pow_mul,geometric_coeff,add_comm n] at ht
  exact ht.trans_ne ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr h.2)


theorem phi_inverse_row (hf : Low3 σ F) (hy : ∀ i,(Y i).coeff 0 = 1) :
    (∏ i,seriesVec Y i)*(varT^σ * recordFunctional F σ (seriesVec Y)⁻¹) =
      geometricSeries (singleRow F Y) := by
  have he (i : Fin 3) : seriesVec Y i * (seriesVec Y i)⁻¹=1 :=
    PowerSeries.mul_inv_cancel _ ((geometric_unit (hy i)).trans_ne one_ne_zero)
  rw [phi_weight hf,Fin.prod_univ_three,Fin.sum_univ_three,singleRow,triple]
  simp only [map_add,map_mul,Pi.inv_apply]
  change _ = geometricSeries (F 0)*seriesVec Y 1*seriesVec Y 2 +
    geometricSeries (F 1)*seriesVec Y 2*seriesVec Y 0 +
    geometricSeries (F 2)*seriesVec Y 0*seriesVec Y 1
  linear_combination
    geometricSeries (F 0)*seriesVec Y 1*seriesVec Y 2*he 0 +
    geometricSeries (F 1)*seriesVec Y 2*seriesVec Y 0*he 1 +
    geometricSeries (F 2)*seriesVec Y 0*seriesVec Y 1*he 2

theorem phi_inverse (hf : Low3 σ F) (hy : ∀ i,(Y i).coeff 0=1) :
    varT^n ∣ recordFunctional F σ (seriesVec Y)⁻¹ ↔ X^(σ+n) ∣ singleRow F Y := by
  have hu : IsUnit (∏ i,seriesVec Y i) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,map_prod]
    simp only [seriesVec,fun i => geometric_unit (hy i),prod_const_one,isUnit_one]
  rw [← geometric_divides,← phi_inverse_row hf hy,hu.dvd_mul_left,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ PowerSeries.X_ne_zero)]

end StanleyM3.Cross
