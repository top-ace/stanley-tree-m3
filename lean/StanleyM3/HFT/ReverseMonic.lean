module
public import StanleyM3.HFT.ExtendPlace

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}

def along (K : Type) [Field K] [Algebra K E] (t : E) : K[X] →+* E :=
  (aeval t).toRingHom

def revPoly (K : Type) [Field K] [Algebra K E] (t u : E) :=
  (minpoly K⟮t⟯ u).map (algebraMap K⟮t⟯ E)

theorem rev_monic (ha : IsAlgebraic K⟮t⟯ u) : (revPoly K t u).Monic :=
  (minpoly.monic ha.isIntegral).map _

theorem rev_eval (K : Type) [Field K] [Algebra K E] (t u : E) :
    (revPoly K t u).IsRoot u := by
  rw [revPoly,IsRoot.def,eval_map_algebraMap,minpoly.aeval]

theorem rev_degree (K : Type) [Field K] [Algebra K E] (t u : E) :
    (revPoly K t u).natDegree = (minpoly K⟮t⟯ u).natDegree :=
  natDegree_map_eq_of_injective (algebraMap K⟮t⟯ E).injective _

theorem rev_cap (hw : Place.Base K w) (ha : IsAlgebraic K⟮t⟯ u)
    (hc : Cap K t u p) (hz : (revPoly K t u).IsRoot z) : w z ≤ max 1 (w t^p) :=
  conjugate_cap hw ha hc ((mem_roots (rev_monic ha).ne_zero).mpr hz)

theorem polynomial_lift (ht : Transcendental K t) (hm : a ∈ K⟮t⟯)
    (h : ∀ W : ValuationSubring E, Place.Base K W.valuation →
      W.valuation t ≤ 1 → W.valuation a ≤ 1) : ∃ P : K[X], aeval t P = a := by
  obtain ⟨N,Q,he⟩ := (mem_adjoin_simple_iff K _).mp hm
  by_cases hz : aeval t Q = 0
  · exact ⟨0,by rw [he,hz,div_zero,map_zero]⟩
  have hq : Q ≠ 0 := fun e => hz (by rw [e,map_zero])
  have e := (eq_div_iff hz).mp he
  obtain ⟨P,hP⟩ := polynomial_of_bounded ht hq e.symm h
  exact ⟨P,by rw [he,hP,map_mul,mul_div_cancel_left₀ _ hz]⟩

theorem monic_reverse [IsAlgClosed E] (ht : Transcendental K t) (ha : IsAlgebraic K⟮t⟯ u)
    (hc : Cap K t u p) :
    ∃ P : K[X][X], P.Monic ∧ P.map (along K t) = revPoly K t u := by
  have hl : revPoly K t u ∈ lifts (along K t) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    apply polynomial_lift ht
    · rw [revPoly,coeff_map]
      exact ((minpoly K⟮t⟯ u).coeff i).property
    intro W hw htb
    by_contra! bad
    obtain ⟨z,hz,he⟩ := large_root (rev_monic ha) bad
    exact he.not_ge ((rev_cap hw ha hc hz).trans (max_le le_rfl (pow_le_one₀ zero_le htb)))
  obtain ⟨P,hP⟩ := (mem_lifts _).mp hl
  exact ⟨P,monic_of_injective (show Function.Injective (along K t) from
    transcendental_iff_injective.mp ht) (hP.symm ▸ rev_monic ha),hP⟩

theorem some_unbounded [IsAlgClosed E] (hw : Place.Base K w) (ht : 1 < w t)
    (htu : Transcendental K u) (ha : IsAlgebraic K⟮t⟯ u) (hc : Cap K t u p) :
    ∃ z, (revPoly K t u).IsRoot z ∧ 1 < w z := by
  have htr : Transcendental K t := fun hal => ht.not_ge (trivial_alg hw hal)
  obtain ⟨P,hP,he⟩ := monic_reverse htr ha hc
  by_contra! bad
  have hh : revPoly K t u ∈ lifts (algebraMap K E) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    have hb : w ((revPoly K t u).coeff i) ≤ 1 := by
      by_contra! hl
      obtain ⟨z,hz,h⟩ := large_root (rev_monic ha) hl
      exact h.not_ge (bad _ hz)
    rw [← he,coeff_map] at hb ⊢
    change w (aeval t (P.coeff i)) ≤ 1 at hb
    have hd : (P.coeff i).natDegree = 0 := by
      by_contra hd
      rw [hw.large ht (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd))] at hb
      exact (one_lt_pow₀ ht hd).not_ge hb
    exact ⟨_,by rw [eq_C_of_natDegree_eq_zero hd]; exact (aeval_C _ _).symm⟩
  obtain ⟨Q,hQ⟩ := (mem_lifts _).mp hh
  apply htu
  refine ⟨Q,fun e => (rev_monic ha).ne_zero (by rw [← hQ,e,Polynomial.map_zero]),?_⟩
  rw [← eval_map_algebraMap,hQ]
  exact rev_eval _ _ _

end StanleyM3.HFT.Low
