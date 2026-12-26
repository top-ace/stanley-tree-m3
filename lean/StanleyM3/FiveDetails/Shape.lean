module
public import StanleyM3.FiveDetails.Coordinates

/-! Once the room bound is known, the full leading polynomial of the corrected direction has an explicit form. -/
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
def homogeneousTop (a k N : ℕ) (F : R) :=
  (StanleyM3.p (a-k)-StanleyM3.p a)^N*F
variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.late : μ+(m-1)*k+k<w ∧ μ+(m-1)*k+k<j := by
  have := v₀.room
  have := v₀.through
  have := v₀.before
  omega

theorem Variation.raw_shape (i : Fin m) :
    part (freePrice a k) (μ+(m-1)*k) (pderiv (a-j) (core l h)) =
    (-StanleyM3.p a)^(m-1)*eps k j μ a x y i := by
  have hh := v₀.late.2
  have hk : μ+k≤j := by omega
  have ht := v₀.steps hk (t:=0) (by omega) (by rw [Nat.sub_zero];omega) (by intro i hi;omega) i
  simpa only [stair,cell,Nat.sub_zero,pow_zero,mul_one,one_mul,range_zero,sum_empty,add_zero,
    mul_comm] using ht

theorem Variation.fixed_eps (i : Fin m) :
    pderiv a (eps k j μ a x y i)=0 ∧ pderiv (a-k) (eps k j μ a x y i)=0 := by
  have hs := v₀.top
  have hw := v₀.bounded
  exact ⟨Cross.pure_fixed (v₀.eps_pure μ i) (by omega),
    Cross.pure_fixed (v₀.eps_pure μ i) (by omega)⟩

theorem Variation.translated_shape (b i : Fin m) :
    (coord a k x b (pderiv (a-j) (core l h))).coeff (μ+(m-1)*k) =
      emb (homogeneousTop a k (m-1) (eps k j μ a x y i)) := by
  have hj := v₀.late.2
  have hh := v₀.through
  rw [coord,transport_coeff,v₀.translate_part b (v₀.raw_full (by omega)),v₀.raw_shape i,
    map_mul,map_pow,map_neg,subst_at,HighCol.fixed (v₀.fixed_eps i).1,
    shift,one_mul,neg_sub,homogeneousTop]

theorem Variation.shape (hbz : b≠z) (i : Fin m) :
    (direction a k j x y b z).coeff (μ+(m-1)*k)=
      emb (homogeneousTop a k (m-1) (eps k j μ a x y i)) := by
  have hw := v₀.late.1
  obtain ⟨Z,hZ⟩ := v₀.paid_z b
  have h₀ := Cross.zero_partial (Cross.price_a ..) v₀.core_cost
  have hx : X^w ∣ coord a k x b (pderiv a (core l h)) := transport_low h₀ _
  have hz : X^w ∣ coord a k x b (fixedZ a k x b (core l h)) :=
    transport_low ((Cross.zero_partial v₀.price_z v₀.core_cost).sub (h₀.left _)) _
  rw [hZ] at hz
  have h₁ : X^(w-k) ∣ Z := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    have hh := X_pow_dvd_iff.mp hz (d+k) (by omega)
    rwa [coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel] at hh
  rw [v₀.formula hbz Z hZ,coeff_sub,coeff_sub,v₀.translated_shape b i,
    X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hx _) _ (by omega),
    X_pow_dvd_iff.mp (dvd_mul_of_dvd_right h₁ _) _ (by omega),sub_zero,sub_zero]

end StanleyM3.FiveDetails
