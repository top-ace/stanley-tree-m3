module
public import StanleyM3.HFT.NoAffine
public import Mathlib.RingTheory.Valuation.LocalSubring
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Place
variable {K E : Type} [Field K] [Field E] [Algebra K E] {t s u v : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

/-- The valuation is trivial on the field of coefficients. -/
def Base (K : Type) [Field K] [Algebra K E] (w : Valuation E Γ) : Prop :=
  ∀ c : K, w (algebraMap K E c) ≤ 1

theorem Base.eq (h : Base K w) {a : K} (ha : a ≠ 0) :
    w (algebraMap K E a) = 1 := by
  apply le_antisymm (h a)
  have he := h a⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀ (w.pos_iff.mpr ((map_ne_zero_iff _ (algebraMap K E).injective).mpr ha))] at he
  exact he

theorem Base.small (h : Base K w) (ht : w t ≤ 1) (p : K[X]) :
    w (aeval t p) ≤ 1 := by
  rw [aeval_eq_sum_range]
  apply w.map_sum_le
  intro i _
  rw [Algebra.smul_def,map_mul,map_pow]
  exact (mul_le_of_le_one_left zero_le (h _)).trans (pow_le_one₀ zero_le ht)

theorem Base.large (h : Base K w) (ht : 1 < w t) {p : K[X]} (hp : p ≠ 0) :
    w (aeval t p) = w t ^ p.natDegree := by
  have hl : w (p.coeff p.natDegree • t ^ p.natDegree) = w t ^ p.natDegree := by
    rw [Algebra.smul_def,map_mul,map_pow, ← leadingCoeff, h.eq (leadingCoeff_ne_zero.mpr hp),one_mul]
  rw [aeval_eq_sum_range, w.map_sum_eq_of_lt (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · exact hl
  intro i hi
  rw [hl, Algebra.smul_def,map_mul,map_pow]
  simp only [Finset.mem_sdiff,Finset.mem_range,Finset.mem_singleton] at hi
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (h _))
    (pow_lt_pow_right₀ ht (by omega))

/-- A nonconstant denominator has a place of vanishing, at which its
argument and the ground field are bounded. No residue-field assumptions. -/
theorem vanishing (ht : Transcendental K t) {q : K[X]} (hq : 0 < q.natDegree) :
    ∃ W : ValuationSubring E, Base K W.valuation ∧ W.valuation t ≤ 1 ∧
      W.valuation (aeval t q) < 1 := by
  let f := (aeval (R := K) t).toRingHom
  let a := f.rangeRestrict q
  have hn : ¬IsUnit a := by
    let e := RingEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ he => transcendental_iff_injective.mp ht (congrArg Subtype.val he),
        f.rangeRestrict_surjective⟩
    intro ha
    have hu : IsUnit q := by
      change IsUnit (e q) at ha
      simpa using ha.map e.symm
    exact hq.ne' (natDegree_eq_zero_of_isUnit hu)
  obtain ⟨W,hW,hm⟩ := Ideal.image_subset_nonunits_valuationSubring
    (Ideal.span {a}) (mt Ideal.span_singleton_eq_top.mp hn)
  refine ⟨W,fun c => (W.valuation_le_one_iff _).mpr (hW ⟨C c, aeval_C _ _⟩),
    (W.valuation_le_one_iff _).mpr (hW ⟨X, aeval_X _⟩), (W.mem_nonunits_iff).mp ?_⟩
  exact hm ⟨a, Ideal.mem_span_singleton_self _, rfl⟩

theorem infinity (ht : Transcendental K t) :
    ∃ W : ValuationSubring E, Base K W.valuation ∧ 1 < W.valuation t := by
  have hi : Transcendental K t⁻¹ := fun h => ht (by simpa using h.inv)
  obtain ⟨W,hW,_,hw⟩ := vanishing hi (q := X) (by simp)
  have ht0 : t ≠ 0 := fun he => ht (he.symm ▸ isAlgebraic_zero)
  rw [aeval_X,map_inv₀,inv_lt_one₀ (W.valuation.pos_iff.mpr ht0)] at hw
  exact ⟨W,hW,hw⟩

theorem polynomial_of_bounded (ht : Transcendental K t) {N Q : K[X]} (hq : Q ≠ 0)
    (e : aeval t N = u * aeval t Q)
    (hb : ∀ W : ValuationSubring E, Base K W.valuation →
      W.valuation t ≤ 1 → W.valuation u ≤ 1) : Q ∣ N := by
  classical
  let g := EuclideanDomain.gcd N Q
  obtain ⟨q,he⟩ : g ∣ Q := EuclideanDomain.gcd_dvd_right N Q
  have hg : g ≠ 0 := fun h => hq (by rw [he,h,zero_mul])
  have hq' : q ≠ 0 := fun h => hq (by rw [he,h,mul_zero])
  by_cases hd : q.natDegree = 0
  · have hu : IsUnit q := isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq',hd]; rfl)
    rw [he,mul_comm,hu.mul_left_dvd]
    exact EuclideanDomain.gcd_dvd_left N Q
  obtain ⟨W,b,ht',h⟩ := vanishing ht (Nat.pos_of_ne_zero hd)
  have h₀ : aeval t g ≠ 0 := fun hz => hg (transcendental_iff_injective.mp ht
    (hz.trans (map_zero _).symm))
  have ha : (1 : E) = aeval t q * (u * aeval t (EuclideanDomain.gcdA N Q) +
        aeval t (EuclideanDomain.gcdB N Q)) := by
    apply mul_left_cancel₀ h₀
    rw [mul_one]
    have eq := congrArg (aeval t) (EuclideanDomain.gcd_eq_gcd_ab N Q)
    simp only [map_add,map_mul,e] at eq
    refine eq.trans ?_
    rw [show aeval t Q = aeval t g * aeval t q by rw [← map_mul,← he]]
    ring
  have h₁ := congrArg W.valuation ha
  rw [map_one,map_mul] at h₁
  exfalso
  apply h.not_ge
  nth_rw 1 [h₁]
  apply mul_le_of_le_one_right zero_le
  apply (W.valuation.map_add _ _).trans
  rw [map_mul]
  exact max_le ((mul_le_of_le_one_left zero_le (hb W b ht')).trans (b.small ht' _))
    (b.small ht' _)

end StanleyM3.HFT.Place
