module
public import StanleyM3.HFT.CubicDirection

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem linear_leftover {A B : K[X]} (hA : A.Monic) (hB : B.Monic) (he : A ∣ B)
    (hd : B.natDegree = A.natDegree+1) :
    ∃ c, B.IsRoot c := by
  obtain ⟨Q,rfl⟩ := he
  have hm := hA.of_mul_monic_left hB
  rw [natDegree_mul hA.ne_zero hm.ne_zero] at hd
  obtain ⟨c,hc⟩ := exists_root_of_natDegree_eq_one (Nat.add_left_cancel hd)
  exact ⟨c,by rw [IsRoot.def,eval_mul,IsRoot.def.mp hc,mul_zero]⟩

theorem zero_extra {A B : K[X]} (hA : A.Monic) (hB : B.Monic) (he : A ∣ B)
    (hd : B.natDegree ≤ A.natDegree+1) (hn : A.coeff 0 ≠ 0) (hz : B.IsRoot 0) :
    B = A*X := by
  obtain ⟨Q,rfl⟩ := he
  have hm := hA.of_mul_monic_left hB
  rw [natDegree_mul hA.ne_zero hm.ne_zero] at hd
  rw [IsRoot.def,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero] at hz
  have hq := (mul_eq_zero.mp hz).resolve_left hn
  have hd' : Q.natDegree = 1 := by
    by_contra h
    exact hm.ne_zero (by rw [eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega),hq,map_zero])
  rw [hm.eq_X_add_C hd',hq,map_zero,add_zero]

theorem bounded_cubic (h : Reverse K t u P) (hb : Box p (p*P.natDegree) P)
    (hp : 0 < p) (hw : Place.Base K w) (ht : 1 < w t) (hu : w u ≤ 1) (hd : P.natDegree ≤ 3)
    {A : K[X]} (hA : A.Monic) (ha : A.natDegree = 2) (hn : A.coeff 0 ≠ 0)
    (he : A ∣ roof p (p*P.natDegree) P) :
    P.natDegree = 3 ∧ (P.coeff 1).natDegree = 2*p ∧ (P.coeff 2).natDegree ≤ p := by
  obtain ⟨hm,hdeg⟩ := roof_monic p h.monic
  have hh := hb.zero_top hw ht (isAlgebraic_zero (R := K)) (u := u)
    (by rw [zero_mul,sub_zero]; exact hu.trans_lt (one_lt_pow₀ ht hp.ne'))
    (by rw [h.vanish,map_zero]; exact pow_pos (zero_lt_one.trans ht) _)
  have hz : (roof p (p*P.natDegree) P).IsRoot 0 := by
    rw [IsRoot.def]
    apply (algebraMap K E).injective
    rw [← eval_map_apply,map_zero,eval_map_algebraMap]
    exact hh
  have eq := zero_extra hA hm he (by omega) hn hz
  rw [eq,natDegree_mul hA.ne_zero X_ne_zero,natDegree_X,ha] at hdeg
  have h₁ := roof_coeff p (p*P.natDegree) P 1
  rw [eq,coeff_mul_X,hdeg.symm,show p*(2+1)-p*1 = 2*p by omega] at h₁
  rw [h₁] at hn
  have hne : P.coeff 1 ≠ 0 := fun e => hn (by rw [e,coeff_zero])
  have hbound := hb 1 hne
  rw [hdeg.symm] at hbound
  refine ⟨hdeg.symm,natDegree_eq_of_le_of_coeff_ne_zero (by omega) hn,?_⟩
  by_cases h₂ : P.coeff 2 = 0
  · simp [h₂]
  have := hb 2 h₂
  rw [hdeg.symm] at this
  omega

end StanleyM3.HFT.Low
