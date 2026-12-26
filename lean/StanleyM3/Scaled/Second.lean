module
public import StanleyM3.Scaled.Polar

/-! The second row inherits both the low order of the pencil and
the extra L orders of every term involving its first variable. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Scaled
open Polynomial Finset Interpolation
open scoped Classical
variable {F : Type*} [Field F] [CharZero F]
variable {m n c u L w f : ℕ} {i b : Fin m}

variable {R : Type*} [CommRing R]

def form (v y : Fin m → R) (p q : R) := ∏ i,(p+y i+q*v i)

def gap (v y z : Fin m → R) (p q : R) := form v y p q-form v z p q

theorem family_at (v y : Fin m → R) (p a a' : R) (ha : a*a'=1) :
    (family v y p).eval a=(-a)^m*form v y (-a'*p) a' := by
  rw [form,show (-a)^m=∏ _ : Fin m,(-a) by simp,← prod_mul_distrib,family,eval_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [eval_sub,eval_C,eval_mul,eval_X,eval_C]
  linear_combination (v i-p)*ha

theorem family_origin (v y z : Fin m → R) (p : R) :
    (family v y p-family v z p).eval 0=0 := by
  simp only [family,eval_sub,eval_prod,eval_mul,eval_X,zero_mul,sub_self]

variable {A A' E M D η τ y z : Fin m → PowerSeries F}
variable {H Q P : (PowerSeries F)[X]} {a : F}


structure Projective (η y z : Fin m → PowerSeries F) (f L : ℕ) : Prop where
  low : ∀ p q,t F^f ∣ gap η y z p q
  change : ∀ p q,t F^(f+L) ∣ gap η y z p q-gap η y z 0 q

omit [CharZero F] in
theorem at_scalar (y z η : Fin m → PowerSeries F) (p : PowerSeries F) (ha : a≠0) :
    (family η y p-family η z p).eval (PowerSeries.C a)=
    (-PowerSeries.C a)^m*gap η y z (-PowerSeries.C a⁻¹*p) (PowerSeries.C a⁻¹) := by
  have he : PowerSeries.C a*PowerSeries.C a⁻¹=1 := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  rw [eval_sub,family_at _ _ _ _ _ he,family_at _ _ _ _ _ he,← mul_sub,gap]

local instance : CharZero (PowerSeries F) := by
  refine ⟨fun m n h => Nat.cast_injective (R:=F) ?_⟩
  simpa only [map_natCast] using congrArg (red F) h

theorem variation_low (hp : Projective η y z f L) (ht : ∀ i, τ i+τ i=y i+z i) :
    C (t F^f) ∣ variation η (y-z) τ := by
  apply sample
  intro c
  have he : C (t F^f) ∣ family η y (PowerSeries.C c)-family η z (PowerSeries.C c) := by
    apply sample
    intro a
    by_cases h : a=0
    · rw [h,map_zero,family_origin];exact dvd_zero _
    rw [at_scalar y z η _ h]
    exact dvd_mul_of_dvd_right (hp.low ..) _
  have hh := (C_dvd_iff_dvd_coeff ..).mp he 2
  rwa [family_variation ht,dvd_neg] at hh

theorem variation_shift (hp : Projective η y z f L) (ht : ∀ i, τ i+τ i=y i+z i) :
    C (t F^(f+L)) ∣ variation η (y-z) τ-C ((variation η (y-z) τ).eval 0) := by
  let G (p) := family η y p-family η z p
  apply sample
  intro c
  have he : C (t F^(f+L)) ∣ G (PowerSeries.C c) - G 0 := by
    apply sample
    intro a
    unfold G
    by_cases h : a=0
    · rw [h,map_zero,eval_sub,family_origin,family_origin,sub_zero];exact dvd_zero _
    rw [eval_sub,at_scalar y z η _ h,at_scalar y z η _ h,mul_zero,← mul_sub]
    exact dvd_mul_of_dvd_right (hp.change ..) _
  have hh := (C_dvd_iff_dvd_coeff ..).mp he 2
  unfold G at hh
  rw [coeff_sub,family_variation ht,family_variation ht,neg_sub_neg] at hh
  rw [eval_sub,eval_C];exact dvd_neg.mp (by rw [neg_sub];exact hh)

theorem second (hp : Projective η y z f L) (ht : ∀ i, τ i+τ i=y i+z i) :
    ∃ Q, variation η (y-z) τ=C (t F^f)*Q ∧ ∀ j,1≤j → t F^L ∣ Q.coeff j := by
  obtain ⟨Q,hQ⟩ := variation_low hp ht
  refine ⟨Q,hQ,?_⟩
  intro j hj
  have he := (C_dvd_iff_dvd_coeff ..).mp (variation_shift hp ht) j
  rw [coeff_sub,coeff_C,ite_eq_right (by omega),sub_zero,hQ,coeff_C_mul,pow_add] at he
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ t_nonzero)).mp he

end StanleyM3.Scaled
