module
public import StanleyM3.HFT.ConjugateValues
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

open Unused
def pureIso {ι : Type} {f : ι → E} (hf : AlgebraicIndependent K f) :
    FractionRing (MvPolynomial ι K) ≃+* ↥(IntermediateField.adjoin K (Set.range f)) :=
  hf.aevalEquivField.toRingEquiv
theorem lower_cyclotomic [CharZero E] {π : R →+* E} {h : ℕ}
    (hi : Independent π r) (hr : h < r) : Cyclotomic (lower π h) := by
  let t := Set.Icc 1 h
  have ht (i : t) : 1 ≤ i.val ∧ i.val ≤ h := i.property
  have hf (a : MvPolynomial t ℚ) :
      cut h (MvPolynomial.rename Subtype.val a) = MvPolynomial.rename Subtype.val a := by
    have : (cut h).comp (MvPolynomial.rename (Subtype.val : t → ℕ)) =
        MvPolynomial.rename Subtype.val := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,MvPolynomial.rename_X]
      exact cut_p (ht i).1 (ht i).2
    exact DFunLike.congr_fun this a
  have hind : AlgebraicIndepOn ℚ (π ∘ p) t := by
    rw [AlgebraicIndepOn,algebraicIndependent_iff_injective_aeval]
    let φ : R →ₐ[ℚ] E := ⟨π,π.map_rat_algebraMap⟩
    have hh : MvPolynomial.aeval (fun i : t => (π ∘ p) i.val) =
        φ.comp (MvPolynomial.rename Subtype.val) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X,AlgHom.comp_apply,MvPolynomial.rename_X]
      rfl
    rw [hh]
    intro a b e
    exact MvPolynomial.rename_injective _ Subtype.val_injective
      (hi h hr _ _ (hf a) (hf b) e)
  intro n hn
  unfold lower
  rw [Set.image_eq_range]
  let e := pureIso (f := fun i : t => (π ∘ p) i.val) hind
  have hm := cyclotomic_pure t (FractionRing (MvPolynomial t ℚ)) hn
  have hz := (MulEquiv.irreducible_iff (mapEquiv e).toMulEquiv).mpr hm
  change Irreducible (mapEquiv e (cyclotomic n _)) at hz
  rw [mapEquiv_apply,map_cyclotomic] at hz
  exact hz

theorem pure_power [CharZero K] (hc : Cyclotomic K) (hr : 0 < r)
    (hz : IsPrimitiveRoot z r) {c : K} (he : z^j = algebraMap K E c) :
    r ∣ 2*j := by
  let : NeZero r := ⟨hr.ne'⟩
  have hi : IsConjRoot K z z⁻¹ :=
    (hz.minpoly_eq_cyclotomic_of_irreducible (hc _ hr)).symm.trans
      (hz.inv.minpoly_eq_cyclotomic_of_irreducible (hc _ hr))
  have h₀ : aeval z (X^j - C c) = 0 := by rw [map_sub,map_pow,aeval_C,aeval_X,he,sub_self]
  have hp := minpoly.dvd K z h₀
  rw [show minpoly K z = minpoly K z⁻¹ from hi] at hp
  have e := aeval_eq_zero_of_dvd_aeval_eq_zero hp (minpoly.aeval K z⁻¹)
  rw [map_sub,map_pow,aeval_C,aeval_X,← he,sub_eq_zero,inv_pow] at e
  apply hz.dvd_of_pow_eq_one
  rw [two_mul,pow_add]
  exact (congrArg (fun b => z^j * b) e.symm).trans (mul_inv_cancel₀ (pow_ne_zero _ (hz.ne_zero hr.ne')))
end StanleyM3.HFT.Branch
