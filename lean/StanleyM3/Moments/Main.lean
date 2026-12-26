module
public import StanleyM3.Moments.Shifted
public import StanleyM3.Moments.Polygon

/-! ## Power sums and interpolation at distinct labels

* `powers`, `powers_full`, `powers_short` use coefficients of genuine formal
  series through degree L, allowing one logarithm row in `powers` and
  `powers_short`. The independent nilpotent-algebra version is `powers_nilpotent`.
* `divided_affine` and `ratios` give the two divided-difference assertions.
  The hypothesis `balanced` compares actual multisets, with multiplicity.
* `polygon` proves the degree, the size restriction and the regular polygon
  coordinates on a nonempty open set of rational specializations. Its
  rational version uses `polygon_rat` and `polygon_rat_coordinates`.
* `Quadratic.cubic_moment` and `ratios_pure` expose the nonvanishing cubic
  moment subsequently needed in the last-column argument. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Polynomial Finset
variable {m : ℕ} {K : Type*} [Field K] [CharZero K]
variable {q : K[X]} {b v w : Fin m → K}

omit [CharZero K] in
theorem Quadratic.cubic_moment (h : Quadratic b q) :
    ∑ i, (alpha b i)^3 * (b i)^(m-3) = q.coeff 2 := by
  have hs := h.size
  have he : 2*1+1+(m-3) = m := by omega
  exact (odd_moment h.inj h.degree h.values he.le).trans
    ((ite_eq_left he).trans (pow_one _))

theorem Quadratic.cubic_moment_ne (h : Quadratic b q) :
    ∑ i, (alpha b i)^3 * (b i)^(m-3) ≠ 0 := by
  rw [h.cubic_moment]
  exact h.top_ne

theorem ratios_pure (σ : Type) {F : Type} [Field F] [CharZero F]
    [Algebra (MvPolynomial σ ℚ) F] [IsFractionRing (MvPolynomial σ ℚ) F]
    {b v w : Fin m → F} (hm : 3 ≤ m) (hb : Function.Injective b)
    (h : balanced (entry b v w)) :
    ∃ A β γ : F, (∀ i, v i = A + β * b i + γ * alpha b i ∧
      w i = A + β * b i - γ * alpha b i) ∧
      (γ ≠ 0 → (m = 3 ∨ m = 4 ∨ m = 6) ∧
        ∑ i, (alpha b i)^3 * (b i)^(m-3) ≠ 0) := by
  obtain ⟨A,β,γ,he,hq⟩ := ratios hb h
  refine ⟨A,β,γ,he,fun hg => ?_⟩
  obtain ⟨Q,hd,hv⟩ := hq hg
  have hQ : Quadratic b Q := ⟨hm,hb,hd,hv⟩
  exact ⟨(polygon_pure σ hQ).2,hQ.cubic_moment_ne⟩

end StanleyM3.Moments
