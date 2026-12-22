module
public import StanleyM3.HFT.BranchChoice

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}

/-- Extend a valuation from a subfield while preserving its full order.
There is no rank-one hypothesis. -/
theorem extend_place {L : Type} [Field L] (ι : L →+* E) (v : Valuation L Γ) :
    ∃ W : ValuationSubring E, ∀ a b : L, v a ≤ v b ↔ W.valuation (ι a) ≤ W.valuation (ι b) := by
  let B := v.valuationSubring.toSubring.map ι
  have lift (x : B) : ∃ a, ι a = x.val ∧ v a ≤ 1 := by
    obtain ⟨a,h,e⟩ := Subring.mem_map.mp x.property
    exact ⟨a,e,(v.mem_valuationSubring_iff a).mp h⟩
  let I : Ideal B := {
    carrier := {x | ∃ a, ι a = x.val ∧ v a < 1}
    zero_mem' := ⟨0, map_zero ι,by simp⟩
    add_mem' := by
      rintro x y ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
      exact ⟨a+b,by rw [map_add,ha,hb]; rfl,(v.map_add _ _).trans_lt (max_lt ha' hb')⟩
    smul_mem' := by
      rintro x y ⟨b,hb,hb'⟩
      obtain ⟨a,ha,ha'⟩ := lift x
      exact ⟨a*b,by rw [map_mul,ha,hb]; rfl,by
        rw [map_mul]; exact (mul_le_of_le_one_left zero_le ha').trans_lt hb'⟩ }
  have hI : I ≠ ⊤ := by
    intro e
    have h : (1:B) ∈ I := by rw [e]; exact Submodule.mem_top
    obtain ⟨a,ha,ha'⟩ := h
    have he : a = 1 := ι.injective (ha.trans (map_one ι).symm)
    rw [he,map_one] at ha'
    exact lt_irrefl _ ha'
  obtain ⟨W,hW,hI'⟩ := I.image_subset_nonunits_valuationSubring hI
  have bound (a : L) (ha : v a ≤ 1) : ι a ∈ B :=
    Subring.mem_map.mpr ⟨a,(v.mem_valuationSubring_iff a).mpr ha,rfl⟩
  have strict (a : L) (ha : v a < 1) : W.valuation (ι a) < 1 :=
    W.mem_nonunits_iff.mp (hI' ⟨⟨_,bound a ha.le⟩,⟨a,rfl,ha⟩,rfl⟩)
  have le (a b : L) (h : v a ≤ v b) : W.valuation (ι a) ≤ W.valuation (ι b) := by
    by_cases hb : b = 0
    · rw [hb,map_zero,nonpos_iff_eq_zero] at h
      rw [(map_eq_zero_iff _ ι.injective).mpr (v.zero_iff.mp h),map_zero]
      exact zero_le
    have hh := (W.valuation_le_one_iff _).mpr (hW (bound (a/b) (by
      rw [map_div₀,div_le_one₀ (v.pos_iff.mpr hb)]; exact h)))
    rwa [map_div₀,map_div₀,div_le_one₀ (W.valuation.pos_iff.mpr
      ((map_ne_zero_iff ι ι.injective).mpr hb))] at hh
  refine ⟨W,fun a b => ⟨le a b,fun h => le_of_not_gt fun h' => ?_⟩⟩
  have hp := zero_le.trans_lt h'
  have he := strict (b/a) (by rwa [map_div₀,div_lt_one₀ hp])
  rw [map_div₀,map_div₀,div_lt_one₀ (W.valuation.pos_iff.mpr
    ((map_ne_zero_iff ι ι.injective).mpr (v.pos_iff.mp hp)))] at he
  exact he.not_ge h


def Cap (K : Type) [Field K] [Algebra K E] (t u : E) (p : ℕ) :=
  ∀ W : ValuationSubring E, Place.Base K W.valuation →
    W.valuation u ≤ max 1 (W.valuation t^p)

theorem conjugate_cap (hw : Place.Base K w) (ha : IsAlgebraic K⟮t⟯ u)
    (hc : Cap K t u p) (hz : z ∈ (minpoly K⟮t⟯ u).aroots E) :
    w z ≤ max 1 (w t^p) := by
  let F := K⟮t⟯
  let L := F⟮u⟯
  let φ : L →ₐ[F] E := (algHomAdjoinIntegralEquiv F ha.isIntegral).symm ⟨z,hz⟩
  let ι := algebraMap L E
  obtain ⟨W,hW⟩ := extend_place ι (w.comap φ.toRingHom)
  have h (b : F) : ι (algebraMap F L b) = algebraMap F E b := by
    exact IsScalarTower.algebraMap_apply F L E b |>.symm
  have h' (b : F) : w (algebraMap F E b) ≤ 1 ↔ W.valuation (algebraMap F E b) ≤ 1 := by
    have e := hW (algebraMap F L b) 1
    simp only [Valuation.comap_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      AlgHom.commutes,map_one,h] at e
    exact e
  have hb : Place.Base K W.valuation := by
    intro c
    rw [IsScalarTower.algebraMap_apply K F E]
    exact (h' _).mp (by rw [← IsScalarTower.algebraMap_apply]; exact hw c)
  let a := AdjoinSimple.gen F u
  have ea : φ a = z := algHomAdjoinIntegralEquiv_symm_apply_gen F ha.isIntegral ⟨z,hz⟩
  have ea' : ι a = u := rfl
  have transfer (b : F) : w z ≤ w (algebraMap F E b) ↔ W.valuation u ≤ W.valuation (algebraMap F E b) := by
    have e := hW a (algebraMap F L b)
    simp only [Valuation.comap_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      AlgHom.commutes,h,ea,ea'] at e
    exact e
  have e₁ := transfer 1
  have e₂ := transfer ((AdjoinSimple.gen K t)^p)
  rw [map_one,map_one,map_one] at e₁
  rw [map_pow,map_pow,map_pow] at e₂
  exact (le_max_iff.mpr ((le_max_iff.mp (hc W hb)).imp e₁.mpr e₂.mpr))

end StanleyM3.HFT.Low
