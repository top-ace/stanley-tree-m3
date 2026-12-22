module
public import StanleyM3.HFT.Octagon

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem lift_near (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K⟮t⟯ u)
    (hz : z ∈ (minpoly K⟮t⟯ u).aroots E) (c : K)
    (hc : w (z-algebraMap K E c*t^p) < w t^p) :
    ∃ W : ValuationSubring E, Place.Base K W.valuation ∧ 1 < W.valuation t ∧
      W.valuation (u-algebraMap K E c*t^p) < W.valuation t^p := by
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

  have htt : 1 < W.valuation t :=
    lt_of_not_ge fun hle => ht.not_ge ((h' (AdjoinSimple.gen K t)).mpr hle)
  refine ⟨W,hb,htt,?_⟩
  let T := AdjoinSimple.gen K t
  have e := hW (algebraMap F L (T^p)) (a - algebraMap F L (algebraMap K F c * T^p))
  simp only [Valuation.comap_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_sub,AlgHom.commutes,h,ea,ea'] at e
  rw [map_mul,map_pow,← IsScalarTower.algebraMap_apply,map_pow,map_pow] at e
  exact lt_of_not_ge fun he => hc.not_ge (e.mpr he)

theorem Reverse.lift [IsAlgClosed E] (h : Reverse K t u P)
    (hb : Box p (p*P.natDegree) P) {c : K}
    (hc : (roof p (p*P.natDegree) P).IsRoot c) :
    ∃ W : ValuationSubring E, Place.Base K W.valuation ∧ 1 < W.valuation t ∧
      W.valuation (u-algebraMap K E c*t^p) < W.valuation t^p := by
  obtain ⟨W,hw,ht⟩ := infinity h.tr
  have hl := hb.approx hw ht (hw c) (u := algebraMap K E c*t^p)
    (by rw [sub_self,map_zero]; exact pow_pos (zero_lt_one.trans ht) _)
  rw [aeval_algebraMap_apply,show aeval c (roof p (p*P.natDegree) P) = 0 by simpa [aeval_def] using IsRoot.def.mp hc,map_zero,zero_mul,sub_zero,val₂,
    h.eqn,pow_mul,← h.monic.natDegree_map (along K t),h.eqn] at hl
  obtain ⟨z,hz,he⟩ := near_root (rev_monic h.alg) hl
  rw [W.valuation.map_sub_swap] at he
  exact lift_near hw ht h.alg ((mem_roots (rev_monic h.alg).ne_zero).mpr hz) c he

end StanleyM3.HFT.Low
