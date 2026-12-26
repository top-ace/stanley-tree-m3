module
public import StanleyM3.Moments.PolygonOrbit
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The real and imaginary coordinates of a regular polygon at any
real specialization for which the labels remain distinct. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Polynomial Finset
open scoped Real
variable {m : ℕ} {b : Fin m → ℝ} {q : ℝ[X]}

/-- Separate scaling of the two axes. The real scale is absorbed into z,
so the real coordinates are exactly the centred labels. -/
def PolygonCoordinates (b : Fin m → ℝ) : Prop :=
  ∃ (u : ℝ) (z : ℂ) (σ : Equiv.Perm (Fin m)),
    0 < u ∧ z ≠ 0 ∧ ∀ k : Fin m,
      let w := Complex.exp (2 * π * Complex.I / m) ^ k.val * z
      w.re = b (σ k) - mean b ∧ u * w.im = alpha b (σ k)

theorem Quadratic.top_neg (h : Quadratic b q) : q.coeff 2 < 0 := by
  by_contra! hn
  have hm := h.size
  let t := Real.sqrt (q.coeff 2)
  have ht : t^2 = q.coeff 2 := Real.sq_sqrt hn
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let k : Fin m := ⟨2,by omega⟩
  have he (l : Fin m) (hl : i ≠ l) : turn b t i l = -1 := by
    have hp := (pow_eq_one_iff_of_ne_zero (show m ≠ 0 by omega)).mp (h.turn_power ht i l)
    exact (hp.resolve_left (mt (h.turn_eq_one ht).mp hl)).1
  have hij : i ≠ j := fun e => by have : (0 : ℕ) = 1 := congrArg Fin.val e; omega
  have hik : i ≠ k := fun e => by have : (0 : ℕ) = 2 := congrArg Fin.val e; omega
  have hjk := h.turn_inj ht i ((he j hij).trans (he k hik).symm)
  have : (1 : ℕ) = 2 := congrArg Fin.val hjk
  omega

theorem Quadratic.coordinates (h : Quadratic b q) : PolygonCoordinates b := by
  have hm := h.size
  let φ : ℝ →+* ℂ := Complex.ofRealHom
  let u : ℝ := Real.sqrt (-q.coeff 2)
  have hu : 0 < u := Real.sqrt_pos.mpr (neg_pos.mpr h.top_neg)
  let t : ℂ := -((u : ℂ) * Complex.I)
  have ht : t ^ 2 = (q.map φ).coeff 2 := by
    rw [coeff_map]
    change (-((u : ℂ) * Complex.I)) ^ 2 = ↑(q.coeff 2)
    rw [neg_sq,mul_pow,Complex.I_sq,← Complex.ofReal_pow,
      show u^2 = -q.coeff 2 from Real.sq_sqrt (neg_nonneg.mpr h.top_neg.le),Complex.ofReal_neg]
    ring
  let ζ := Complex.exp (2 * π * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  let z := vertex (φ ∘ b) (q.map φ) t
  have hz (i : Fin m) : z i = ↑(b i - mean b) + ↑(alpha b i / u) * Complex.I := by
    change vertex _ _ _ _ = _
    rw [vertex,← (h.map φ).mean_eq_axis ht hζ,← mean_map,Function.comp_apply,← alpha_map]
    change (b i : ℂ) - ↑(mean b) + ↑(alpha b i) / (-((u : ℂ) * Complex.I)) = _
    rw [Complex.ofReal_sub,Complex.ofReal_div]
    congr 1
    rw [div_eq_iff (show -((u : ℂ) * Complex.I) ≠ 0 by
      exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne') Complex.I_ne_zero))]
    have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have hcoord (i : Fin m) : (z i).re = b i - mean b ∧ u * (z i).im = alpha b i := by
    rw [hz]
    simp [mul_div_cancel₀ _ hu.ne']
  let i : Fin m := ⟨0,by omega⟩
  obtain ⟨σ,hσ⟩ := (h.map φ).orbit ht hζ i
  refine ⟨u,z i,σ,hu,?_,fun k => ?_⟩
  · intro he
    have h₀ := (hcoord i).2
    rw [he,Complex.zero_im,mul_zero] at h₀
    exact alpha_ne h.inj i h₀.symm
  have he : z (σ k) = ζ ^ k.val * z i := hσ k
  change (ζ ^ k.val * z i).re = _ ∧ u * (ζ ^ k.val * z i).im = _
  rw [← he]
  exact hcoord _

end StanleyM3.Moments
