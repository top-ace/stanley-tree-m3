module
public import StanleyM3.HFT.TopValue

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}

open Module WeightFace
theorem eight_degree [CharZero E] [CharZero K] [IsAlgClosure K E] (hc : Cyclotomic K)
    (hd : RootDegrees K b 8 2) (he : 1 + b*a^8 = 0) : (minpoly K a).natDegree = 2 := by
  let _ : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have hu := hd.1 _ he
  have hn : a ≠ 0 := by intro hz; simp [hz] at he
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E 8
  have hv := hd.1 (a*ζ) (by rw [mul_pow,hζ.pow_eq_one,mul_one]; exact he)
  let H := K⟮a⟯ ⊔ K⟮a*ζ⟯
  have hf (z : E) := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) z)
  let _ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) a)
  let _ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) (a*ζ))
  have hz : K⟮ζ⟯ ≤ H := by
    rw [adjoin_simple_le_iff]
    have hm := H.div_mem ((show K⟮a*ζ⟯ ≤ H from le_sup_right) (mem_adjoin_simple_self K _))
      ((show K⟮a⟯ ≤ H from le_sup_left) (mem_adjoin_simple_self K _))
    rwa [mul_div_cancel_left₀ _ hn] at hm
  have hdiv := finrank_dvd_of_le_right hz
  rw [hf,← hζ.minpoly_eq_cyclotomic_of_irreducible (hc _ (by decide)),natDegree_cyclotomic,
    phi8] at hdiv
  have h₄ := Nat.le_of_dvd (Module.finrank_pos (R := K) (M := H)) hdiv
  have hhh := h₄.trans (finrank_sup_le K⟮a⟯ K⟮a*ζ⟯)
  rw [hf,hf] at hhh
  exact le_antisymm hu (by nlinarith)

theorem residue_ratio [IsAlgClosed E] (hw : Place.Base K w) (ht : 1 < w t)
    (ha : IsAlgebraic K⟮t⟯ u) (hu : w u = w t^p) :
    ∃ a, IsAlgebraic K a ∧ a ≠ 0 ∧ w (u-a*t^p) < w t^p := by
  have hp := pow_pos (zero_lt_one.trans ht) p
  have he : w (u/t^p) = 1 := by rw [map_div₀,map_pow,hu,div_self hp.ne']
  have hh : IsAlgebraic K⟮t⟯ t := isAlgebraic_algebraMap (AdjoinSimple.gen K t)
  obtain ⟨a,hal,hn⟩ := residue_scalar hw ht (mem_algebraicClosure_iff.mp
    (div_mem (mem_algebraicClosure_iff.mpr ha) (mem_algebraicClosure_iff.mpr (hh.pow p)))) he.le
  have ht₀ : t^p ≠ 0 := w.pos_iff.mp (by rwa [map_pow])
  refine ⟨a,hal,fun e => ?_,?_⟩
  · rw [e,sub_zero,he] at hn
    exact lt_irrefl _ hn
  rw [show u-a*t^p = (u/t^p-a)*t^p by rw [sub_mul,div_mul_cancel₀ _ ht₀],map_mul,map_pow]
  exact mul_lt_of_lt_one_left hp hn

theorem transfer_lead (hw : Place.Base K w) (ht : 1 < w t)
    (ha : IsAlgebraic K a) (hb : IsAlgebraic K b) (hu : w (u-a*t^p) < w t^p)
    (he : w (t^(p*r) - -b*u^r) < w t^(p*r)) : 1 + b*a^r = 0 := by
  have hp := zero_lt_one.trans ht
  have hv := approx_pow (pow_pos hp p) (show w (a*t^p) ≤ w t^p by
    rw [map_mul,map_pow]; exact mul_le_of_le_one_left zero_le (trivial_alg hw ha)) hu r
  have hi : w (-b*u^r - -b*(a*t^p)^r) < w t^(p*r) := by
    rw [← mul_sub,map_mul,w.map_neg,pow_mul]
    exact (mul_le_of_le_one_left zero_le (trivial_alg hw hb)).trans_lt hv
  have hs := near_chain he hi
  rw [mul_pow,← pow_mul,show t^(p*r) - -b*(a^r*t^(p*r)) = (1+b*a^r)*t^(p*r) by ring,
    map_mul,map_pow] at hs
  by_contra hn
  rw [unit_alg hw ((isAlgebraic_one).add (hb.mul (ha.pow _))) hn,one_mul] at hs
  exact lt_irrefl _ hs

end StanleyM3.HFT.Low
