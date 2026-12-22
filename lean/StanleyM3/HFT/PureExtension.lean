module
public import StanleyM3.HFT.GaloisOrbits
public import StanleyM3.HFT.Gauss
public import Mathlib.RingTheory.Polynomial.Basic
@[expose] public section
open Polynomial
noncomputable section
namespace StanleyM3.HFT

/-- Adjoining arbitrarily many indeterminates preserves irreducibility. -/
theorem irr_adjoin (σ : Type) {K : Type} [Field K] {f : K[X]} (hf : Irreducible f) :
    Irreducible (f.map (MvPolynomial.C : K →+* MvPolynomial σ K)) := by
  let E := (MvPolynomial.optionEquivLeft K σ).symm.trans (MvPolynomial.optionEquivRight K σ)
  have he : E.toRingEquiv.toRingHom.comp (mapRingHom MvPolynomial.C) =
      (MvPolynomial.C : K[X] →+* MvPolynomial σ K[X]) := by
    apply Polynomial.ringHom_ext
    · intro a
      change E ((C a).map _) = _
      rw [Polynomial.map_C,← MvPolynomial.optionEquivLeft_C]
      simp [E]
    · change E (X.map _) = _
      rw [Polynomial.map_X,← MvPolynomial.optionEquivLeft_X_none]
      simp [E]
  have eq : E (f.map MvPolynomial.C) = MvPolynomial.C f := DFunLike.congr_fun he f
  apply Prime.irreducible
  rw [← MulEquiv.prime_iff E.toMulEquiv]
  change Prime (E _)
  rw [eq,MvPolynomial.prime_C_iff]
  exact hf.prime

theorem cyclotomic_pure (σ : Type) (K : Type) [Field K] [Algebra (MvPolynomial σ ℚ) K]
    [IsFractionRing (MvPolynomial σ ℚ) K] {m : ℕ} (hm : 0 < m) :
    Irreducible (cyclotomic m K) := by
  have h := irr_adjoin σ (cyclotomic.irreducible_rat hm)
  rw [map_cyclotomic] at h
  rw [← map_cyclotomic m (algebraMap (MvPolynomial σ ℚ) K)]
  exact (cyclotomic.monic _ _).isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp h

/-- Paper §3, Lemma 'Affine orbits', over the field of rational functions
in an arbitrary set of variables. The roots are taken in an algebraic closure. -/
theorem orbits (σ : Type) (K : Type) [Field K] [CharZero K]
    [Algebra (MvPolynomial σ ℚ) K] [IsFractionRing (MvPolynomial σ ℚ) K]
    {L : Type} [Field L] [Algebra K L] [IsAlgClosure K L]
    {m : ℕ} [NeZero m] {ζ a : L} (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0) :
    ∃ i : ZMod m, m.totient ≤ Affine.loss m * (minpoly K (a * ζ^i.val)).natDegree :=
  Galois.degree_orbit K hζ ha (cyclotomic_pure σ K (NeZero.pos _))

end StanleyM3.HFT
