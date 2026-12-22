module
public import StanleyM3.HFT.TopForm

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem Box.approx (h : Box p n P) (hw : Place.Base K w) (ht : 1 < w t)
    (ha : w a ≤ 1) (hu : w (u-a*t^p) < w t^p) :
    w (val₂ P t u - aeval a (roof p n P)*t^n) < w t^n := by
  have hb : w (a*t^p) ≤ w t^p := by
    rw [map_mul,map_pow]; exact mul_le_of_le_one_left zero_le ha
  have hp := zero_lt_one.trans ht
  have hh (i : ℕ) (_ : i ∈ Finset.range (P.natDegree+1)) :
      w (aeval t (P.coeff i)*u^i - algebraMap K E ((P.coeff i).coeff (n-p*i))*a^i*t^n) < w t^n := by
    by_cases hi : P.coeff i = 0
    · simpa [hi] using pow_pos hp n
    have hi' := h i hi
    have h₁ := single_lead hw ht (show (P.coeff i).natDegree ≤ n-p*i by omega)
    have h₂ := approx_pow (pow_pos hp p) hb hu i
    have h₃ := approx_mul (pow_pos hp _) (pow_pos (pow_pos hp p) i)
      (by rw [map_mul,map_pow]; exact mul_le_of_le_one_left zero_le (hw _))
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hb _) h₁ h₂
    rw [mul_pow,← pow_mul,← pow_mul,← pow_add,Nat.sub_add_cancel (show p*i ≤ n by omega)] at h₃
    rw [show algebraMap K E ((P.coeff i).coeff (n-p*i))*t^(n-p*i)*(a^i*t^(p*i)) =
       algebraMap K E ((P.coeff i).coeff (n-p*i))*a^i*t^n by
         conv_rhs => arg 2; rw [← Nat.sub_add_cancel (show p*i ≤ n by omega),pow_add]
         ring] at h₃
    exact h₃
  have H := w.map_sum_lt (pow_pos hp n).ne' hh
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at H
  rw [val₂,eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le),roof,map_sum]
  simp only [coeff_map,map_mul,aeval_C,map_pow,aeval_X]
  exact H

theorem Box.zero_top (h : Box p n P) (hw : Place.Base K w) (ht : 1 < w t)
    (ha : IsAlgebraic K a) (hu : w (u-a*t^p) < w t^p)
    (he : w (val₂ P t u) < w t^n) : aeval a (roof p n P) = 0 := by
  have h₁ := h.approx hw ht (trivial_alg hw ha) hu
  have h₂ := near_chain (a := 0) (by rwa [zero_sub,w.map_neg]) h₁
  rw [zero_sub,w.map_neg,map_mul,map_pow] at h₂
  by_contra hn
  have hi : IsAlgebraic K (aeval a (roof p n P)) :=
    by
      rw [aeval_eq_sum_range]; simp only [Algebra.smul_def]
      apply mem_algebraicClosure_iff.mp
      exact sum_mem fun i _ => mem_algebraicClosure_iff.mpr ((isAlgebraic_algebraMap _).mul (ha.pow _))
  rw [unit_alg hw hi hn,one_mul] at h₂
  exact lt_irrefl _ h₂


theorem detect (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a)
    (hu : w (u-a*t^p) < w t^p) (he : w (val₂ P t u) < 1)
    (hd : P.natDegree < (minpoly K a).natDegree) : P = 0 := by
  by_contra hn
  let g := fun i => (P.coeff i).natDegree + p*i
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ g (support_nonempty.mpr hn)
  have hb : Box p (g i) P := fun b h => hm b (mem_support_iff.mpr h)
  have hz := hb.zero_top hw ht ha hu (he.trans_le (one_le_pow₀ ht.le))
  have hne : roof p (g i) P ≠ 0 := by
    intro e
    have h := roof_coeff p (g i) P i
    rw [e,coeff_zero,show g i - p*i = (P.coeff i).natDegree from Nat.add_sub_cancel ..,
      ← leadingCoeff] at h
    exact leadingCoeff_ne_zero.mpr (mem_support_iff.mp hi) h.symm
  exact hd.not_ge ((natDegree_le_of_dvd (minpoly.dvd K a hz) hne).trans (roof_bound ..))

theorem Reverse.leading (h : Reverse K t u P) (hb : Box p (p*P.natDegree) P)
    (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a)
    (hu : w (u-a*t^p) < w t^p) : minpoly K a ∣ roof p (p*P.natDegree) P :=
  minpoly.dvd K a (hb.zero_top hw ht ha hu (by
    rw [h.vanish,map_zero]; exact pow_pos (zero_lt_one.trans ht) _))

end StanleyM3.HFT.Low
