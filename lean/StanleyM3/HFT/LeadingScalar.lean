module
public import StanleyM3.HFT.Scale
public import Mathlib.RingTheory.Valuation.Algebraic
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}

theorem exchange (ht : Transcendental K t) (ha : IsAlgebraic K⟮u⟯ t) :
    IsAlgebraic K⟮t⟯ u := by
  by_contra h
  have hu : Transcendental K⟮t⟯ u := h
  let f := fun _ : Unit => t
  have h1 : AlgebraicIndependent K f := algebraicIndependent_unique_type_iff.mpr ht
  have h2 := (h1.option_iff_transcendental u).mpr (by
    rw [show Set.range f = {t} by ext; simp [f]]
    exact IntermediateField.transcendental_adjoin_iff.mp hu)
  have h3 := h2.transcendental_adjoin (s := {none}) (i := some ()) (by simp)
  rw [Set.image_singleton] at h3
  exact (IntermediateField.transcendental_adjoin_iff.mpr h3) ha

theorem residue_scalar [IsAlgClosed E] (hw : Place.Base K w) (hu : 1 < w u)
    (ha : IsAlgebraic K⟮u⟯ t) (ht : w t ≤ 1) :
    ∃ b : E, IsAlgebraic K b ∧ w (t-b) < 1 := by
  by_contra! bad
  have htr : Transcendental K t := fun h => by simpa using bad t h
  have hb (P : K[X]) (hp : P ≠ 0) : w (aeval t P) = 1 := by
    apply le_antisymm (hw.small ht P)
    rw [← eval_map_algebraMap,(IsAlgClosed.splits _).eval_eq_prod_roots,map_mul,
      leadingCoeff_map_of_injective (algebraMap K E).injective,hw.eq (leadingCoeff_ne_zero.mpr hp),
      one_mul]
    have hn : P.map (algebraMap K E) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K E).injective).mpr hp
    have h := prod_lower w (P.map (algebraMap K E)).roots t 1 (by
      intro a h
      have he := (mem_roots hn).mp h
      rw [IsRoot.def,eval_map_algebraMap] at he
      exact bad a ⟨P,hp,he⟩)
    rwa [one_pow] at h
  apply hu.not_ge
  apply trivial_alg _ (exchange htr ha)
  intro c
  obtain ⟨P,Q,e⟩ := (mem_adjoin_simple_iff _ _).mp c.property
  rw [IntermediateField.algebraMap_apply,e,map_div₀]
  by_cases hn : Q = 0
  · rw [hn,map_zero,map_zero,div_zero]; exact zero_le
  rw [hb Q hn,div_one]
  exact hw.small ht _

theorem magnitude (hw : Place.Base K w) (hu : 1 < w u)
    (ha : IsAlgebraic K⟮u⟯ t) (ht : 1 < w t) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p.Coprime q ∧ w t^p = w u^q := by
  obtain ⟨n,a,hn,_,he⟩ := w.exists_map_pow_eq_map_algebraMap_of_isAlgebraic ha
  obtain ⟨P,Q,e⟩ := (mem_adjoin_simple_iff _ _).mp a.property
  rw [IntermediateField.algebraMap_apply,e,map_div₀] at he
  have hp := zero_lt_one.trans ht
  have hP : P ≠ 0 := by
    intro hz
    rw [hz,map_zero,map_zero,zero_div] at he
    exact (pow_pos hp n).ne' he
  have hQ : Q ≠ 0 := by
    intro hz
    rw [hz,map_zero,map_zero,div_zero] at he
    exact (pow_pos hp n).ne' he
  rw [hw.large hu hP,hw.large hu hQ] at he
  have hu₀ := zero_lt_one.trans hu
  have hd : Q.natDegree < P.natDegree := (pow_right_strictMono₀ hu).lt_iff_lt.mp
    ((one_lt_div₀ (pow_pos hu₀ _)).mp ((one_lt_pow₀ ht hn.ne').trans_eq he))
  rw [div_eq_mul_inv,← pow_sub₀ _ hu₀.ne' hd.le] at he
  let m := P.natDegree - Q.natDegree
  have hm : 0 < m := Nat.sub_pos_of_lt hd
  have hg := Nat.gcd_pos_of_pos_left m hn
  have hd₁ := Nat.gcd_dvd_left n m
  have hd₂ := Nat.gcd_dvd_right n m
  refine ⟨_,_,Nat.div_pos (Nat.le_of_dvd hn hd₁) hg,
    Nat.div_pos (Nat.le_of_dvd hm hd₂) hg,Nat.coprime_div_gcd_div_gcd hg,?_⟩
  apply (pow_left_inj₀ zero_le zero_le hg.ne').mp
  rw [← pow_mul,← pow_mul,Nat.div_mul_cancel hd₁,Nat.div_mul_cancel hd₂]
  exact he


theorem leading_scalar [IsAlgClosed E] (hw : Place.Base K w) (hu : 1 < w u)
    (ha : IsAlgebraic K⟮u⟯ t) (ht : 1 < w t) :
    ∃ (p q : ℕ) (y b : E), 0 < p ∧ 0 < q ∧ p.Coprime q ∧ u = y^p ∧
      1 < w y ∧ w t = w y^q ∧ IsAlgebraic K b ∧ b ≠ 0 ∧ w (t-b*y^q) < w t := by
  obtain ⟨p,q,hp,hq,hco,he⟩ := magnitude hw hu ha ht
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq u hp
  have hval : w y^p = w u := by rw [← map_pow,hy]
  have hyl : 1 < w y := by
    by_contra! hb
    exact hu.not_ge (hval ▸ pow_le_one₀ zero_le hb)
  have hty : w t = w y^q := (pow_left_inj₀ zero_le zero_le hp.ne').mp
    (by rw [pow_right_comm _ q,hval,he])
  have hya : IsAlgebraic K⟮u⟯ y := IsAlgebraic.of_pow hp (by
    rw [hy]; exact isAlgebraic_algebraMap (⟨u,mem_adjoin_simple_self K u⟩ : K⟮u⟯))
  have h0 := pow_pos (zero_lt_one.trans hyl) q
  have h₁ : w (t / y^q) = 1 := by rw [map_div₀,map_pow,hty,div_self h0.ne']
  obtain ⟨b,hb,hd⟩ := residue_scalar hw hu (mem_algebraicClosure_iff.mp (div_mem (mem_algebraicClosure_iff.mpr ha) (mem_algebraicClosure_iff.mpr (hya.pow q)))) h₁.le
  have hn : b ≠ 0 := by
    intro h
    rw [h,sub_zero,h₁] at hd
    exact lt_irrefl _ hd
  have hy0 : y^q ≠ 0 := w.pos_iff.mp (by rw [map_pow]; exact h0)
  refine ⟨p,q,y,b,hp,hq,hco,hy.symm,hyl,hty,hb,hn,?_⟩
  rw [show t-b*y^q = (t/y^q-b)*y^q by rw [sub_mul,div_mul_cancel₀ _ hy0],map_mul,map_pow,hty]
  exact mul_lt_of_lt_one_left h0 hd

end StanleyM3.HFT.Low
