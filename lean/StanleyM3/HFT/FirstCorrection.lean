module
public import StanleyM3.HFT.CubicShape

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem correction (hw : Place.Base K w) (ht : 1 < w t) (hu : w u ≤ 1) (hn : u ≠ 0)
    {F : K[X]} {A : K} (hA : A ≠ 0)
    (hs : w (z-algebraMap K E A*t^q) < w t^q) (he : aeval t F = u*z) :
    ∃ (l : ℕ) (b : K), l ≤ q ∧ b ≠ 0 ∧ w (u*t^l-algebraMap K E b) < 1 := by
  have hα : w (algebraMap K E A*t^q) = w t^q := by rw [map_mul,hw.eq hA,map_pow,one_mul]
  have hz := (near_value (hs.trans_eq hα.symm)).trans hα
  have hp := zero_lt_one.trans ht
  have hf : F ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    exact mul_ne_zero hn (w.pos_iff.mp (hz.symm ▸ pow_pos hp q)) he.symm
  have hv : w u*w t^q = w t^F.natDegree := by rw [← hz,← map_mul,← he,hw.large ht hf]
  have hd := (pow_right_strictMono₀ ht).le_iff_le.mp
    (hv.symm.trans_le (mul_le_of_le_one_left zero_le hu))
  have hb := leadingCoeff_ne_zero.mpr hf
  refine ⟨q-F.natDegree,F.leadingCoeff/A,Nat.sub_le ..,div_ne_zero hb hA,?_⟩
  have h₁ := single_lead hw ht (le_refl F.natDegree)
  rw [← leadingCoeff,he] at h₁
  have h₂ : w (u*(algebraMap K E A*t^q)-u*z) < w t^F.natDegree := by
    rw [w.map_sub_swap,← mul_sub,map_mul,← hv]
    exact mul_lt_mul_of_pos_left hs (w.pos_iff.mpr hn)
  have h := near_chain h₂ h₁
  have ha' := (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hA
  have eq : u*(algebraMap K E A*t^q) - algebraMap K E F.leadingCoeff*t^F.natDegree =
      (u*t^(q-F.natDegree)-algebraMap K E (F.leadingCoeff/A))*algebraMap K E A*t^F.natDegree := by
    rw [map_div₀,sub_mul,div_mul_cancel₀ _ ha',sub_mul,mul_right_comm _ (algebraMap K E A),
      mul_assoc u,← pow_add,Nat.sub_add_cancel hd]
    ring
  rw [eq,map_mul,map_mul,hw.eq hA,mul_one,map_pow] at h
  exact (mul_lt_mul_iff_left₀ (pow_pos hp F.natDegree)).mp (by rwa [one_mul])

theorem cubic_line (h : Reverse K t u P) (hw : Place.Base K w) (ht : 1 < w t)
    (hu : w u ≤ 1) (hp : 0 < p) (hd : P.natDegree = 3) (h₁ : (P.coeff 1).natDegree = 2*p)
    (h₂ : (P.coeff 2).natDegree ≤ p) (c : K) :
    ∃ z, w (z-algebraMap K E (P.coeff 1).leadingCoeff*t^(2*p)) < w t^(2*p) ∧
      aeval t (-(P.eval (C c))) = (u-algebraMap K E c)*z := by
  let b := algebraMap K E c
  have hb : w b ≤ 1 := hw c
  let A := aeval t (P.coeff 1)
  let B := aeval t (P.coeff 2)
  have hb' : w B ≤ w t^p := by
    unfold B
    by_cases he : P.coeff 2 = 0
    · rw [he,map_zero,map_zero]; exact zero_le
    rw [hw.large ht he]
    exact pow_le_pow_right₀ ht.le h₂
  have hsmall := pow_lt_pow_right₀ ht (show p < 2*p by omega)
  have hone := one_lt_pow₀ ht (show 2*p ≠ 0 by omega)
  have hl := single_lead hw ht (le_refl (P.coeff 1).natDegree)
  rw [← leadingCoeff,h₁] at hl
  refine ⟨A + (u+b)*B + (u^2+u*b+b^2),?_,?_⟩
  · rw [add_sub_right_comm,add_sub_right_comm A]
    apply (w.map_add _ _).trans_lt
    apply max_lt
    · apply (w.map_add _ _).trans_lt
      rw [map_mul]
      exact max_lt hl ((mul_le_of_le_one_left zero_le ((w.map_add _ _).trans
        (max_le hu hb))).trans_lt (hb'.trans_lt hsmall))
    apply lt_of_le_of_lt _ hone
    apply (w.map_add _ _).trans
    rw [map_pow]
    refine max_le ((w.map_add _ _).trans ?_) (pow_le_one₀ zero_le hb)
    rw [map_pow,map_mul]
    exact max_le (pow_le_one₀ zero_le hu) ((mul_le_of_le_one_right zero_le hb).trans hu)
  have e (v : E) : val₂ P t v = aeval t (P.coeff 0) + A*v + B*v^2 + v^3 := by
    have h₃ : P.coeff 3 = 1 := by rw [← hd]; exact h.monic.leadingCoeff
    rw [val₂,eval_eq_sum_range,h.monic.natDegree_map,hd]
    simp [Finset.sum_range_succ,coeff_map,h₃,A,B,along]
  have hc : aeval t (P.eval (C c)) = val₂ P t b := by
    rw [val₂,show b = along K t (C c) from (aeval_C t c).symm,eval_map_apply]; rfl
  rw [map_neg,hc,← zero_sub,← h.vanish,e,e]
  unfold b
  ring


theorem first_term (h : Reverse K t u P) (hw : Place.Base K w) (ht : 1 < w t)
    (hu : w u ≤ 1) (htr : Transcendental K u) (hp : 0 < p) (hd : P.natDegree = 3)
    (h₁ : (P.coeff 1).natDegree = 2*p) (h₂ : (P.coeff 2).natDegree ≤ p) :
    ∃ (c b : K) (l : ℕ), b ≠ 0 ∧ 0 < l ∧ l ≤ 2*p ∧
      w ((u-algebraMap K E c)*t^l-algebraMap K E b) < 1 := by
  have aux (c : K) :
      ∃ (l : ℕ) (b : K), l ≤ 2*p ∧ b ≠ 0 ∧
        w ((u-algebraMap K E c)*t^l-algebraMap K E b) < 1 := by
    obtain ⟨z,hz,he⟩ := cubic_line h hw ht hu hp hd h₁ h₂ c
    have hn : u ≠ algebraMap K E c := fun e => htr (e.symm ▸ isAlgebraic_algebraMap c)
    exact correction hw ht (by
      rw [sub_eq_add_neg]
      apply (w.map_add _ _).trans
      rw [w.map_neg]; exact max_le hu (hw _)) (sub_ne_zero.mpr hn)
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < (P.coeff 1).natDegree))) hz he
  obtain ⟨l,c,hl,hc,he⟩ := aux 0
  by_cases h0 : l = 0
  · rw [map_zero,sub_zero,h0,pow_zero,mul_one] at he
    obtain ⟨n,b,hn,hb,hb'⟩ := aux c
    refine ⟨c,b,n,hb,Nat.pos_of_ne_zero fun e => ?_,hn,hb'⟩
    rw [e,pow_zero,mul_one] at hb'
    rw [w.map_sub_swap,w.map_sub_eq_of_lt_left (he.trans_eq (hw.eq hb).symm),hw.eq hb] at hb'
    exact lt_irrefl _ hb'
  exact ⟨0,c,l,hc,Nat.pos_of_ne_zero h0,hl,he⟩

end StanleyM3.HFT.Low
