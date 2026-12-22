module
public import StanleyM3.HFT.Secant

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem sec_sum (P : K[X][X]) (t y u : E) : sec t y (val₂ P t u) (val₂ P y u) =
    ∑ i ∈ Finset.range (P.natDegree+1), sec t y (aeval t (P.coeff i)) (aeval y (P.coeff i))*u^i := by
  unfold val₂ sec
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le),
    eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le),← Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_map,coeff_map]
  change (aeval y (P.coeff i)*u^i-aeval t (P.coeff i)*u^i)*t/(y-t) = _
  ring

theorem slope_sum (h : Box p n P) (a : E) :
    ∑ i ∈ Finset.range (P.natDegree+1),
      ((n-p*i : ℕ):E)*algebraMap K E ((P.coeff i).coeff (n-p*i))*a^i =
    (n:E)*aeval a (roof p n P) - (p:E)*a*aeval a (derivative (roof p n P)) := by
  rw [roof,derivative_sum,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul_X_pow,map_mul,map_pow,aeval_C,aeval_X,map_mul,aeval_C,map_mul,map_natCast,map_pow,aeval_X]
  by_cases hi : P.coeff i = 0
  · simp [hi]
  have := h i hi
  rw [Nat.cast_sub (by omega : p*i ≤ n),Nat.cast_mul]
  cases i with
  | zero => simp
  | succ i => rw [Nat.succ_sub_one,pow_succ]; ring

theorem sec_approx (h : Box p n P) (hw : Place.Base K w) (ht : 1 < w t)
    (hy : w (y-t) < w t) (hn : y ≠ t)
    (ha : w a ≤ 1) (hu : w (u-a*t^p) < w t^p) :
    w (sec t y (val₂ P t u) (val₂ P y u) -
      ((n:E)*aeval a (roof p n P) - (p:E)*a*aeval a (derivative (roof p n P)))*t^n) < w t^n := by
  rw [sec_sum,← slope_sum h,Finset.sum_mul,← Finset.sum_sub_distrib]
  have hp := zero_lt_one.trans ht
  refine w.map_sum_lt (pow_pos hp n).ne' ?_
  intro i _
  by_cases hi : P.coeff i = 0
  · simpa [hi,sec] using pow_pos hp n
  have hi' := h i hi
  have hb : w (a*t^p) ≤ w t^p := by
    rw [map_mul,map_pow]; exact mul_le_of_le_one_left zero_le ha
  have h₁ := sec_lead hw ht hy hn (show (P.coeff i).natDegree ≤ n-p*i by omega)
  have h₂ := approx_pow (pow_pos hp p) hb hu i
  have h₃ := approx_mul (pow_pos hp _) (pow_pos (pow_pos hp p) i)
    (by rw [map_mul,map_mul,map_pow]; apply mul_le_of_le_one_left zero_le
        exact (mul_le_of_le_one_right zero_le (hw _)).trans (by simpa using hw ((n-p*i : ℕ):K)))
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hb _) h₁ h₂
  rw [mul_pow,← pow_mul,← pow_mul,← pow_add,Nat.sub_add_cancel (show p*i ≤ n by omega)] at h₃
  rw [show ((n-p*i : ℕ):E)*algebraMap K E ((P.coeff i).coeff (n-p*i))*t^(n-p*i)*(a^i*t^(p*i)) =
       ((n-p*i : ℕ):E)*algebraMap K E ((P.coeff i).coeff (n-p*i))*a^i*t^n by
         conv_rhs => arg 2; rw [← Nat.sub_add_cancel (show p*i ≤ n by omega),pow_add]
         ring] at h₃
  exact h₃


theorem simple_lead [CharZero K] (ha : IsAlgebraic K a) {F : K[X]} (hf : F ≠ 0)
    (he : aeval a F = 0) (hd : F.natDegree < 2*(minpoly K a).natDegree) :
    aeval a (derivative F) ≠ 0 := by
  obtain ⟨G,rfl⟩ := minpoly.dvd K a he
  have hne : G ≠ 0 := right_ne_zero_of_mul hf
  rw [natDegree_mul (minpoly.ne_zero ha.isIntegral) hne] at hd
  rw [derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
  refine mul_ne_zero ((minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval K a)) (fun hz => ?_)
  have := natDegree_le_of_dvd (minpoly.dvd K a hz) hne
  omega

theorem reverse_distance [CharZero K] [CharZero E] (h : Reverse K t u P)
    (hb : Box p (p*P.natDegree) P) (hp : 0 < p) (hw : Place.Base K w) (ht : 1 < w t)
    (hy : w (y-t) < w t) (hn : y ≠ t)
    (ha : IsAlgebraic K a) (ha' : a ≠ 0) (hu : w (u-a*t^p) < w t^p)
    (hd : P.natDegree < 2*(minpoly K a).natDegree) :
    w (val₂ P y u)*w t = w t^(p*P.natDegree)*w (y-t) := by
  have he := hb.zero_top hw ht ha hu (by rw [h.vanish,map_zero]; exact pow_pos (zero_lt_one.trans ht) _)
  have hf := roof_monic p h.monic
  have hs := simple_lead ha hf.1.ne_zero he (hf.2.trans_lt hd)
  have e := sec_approx hb hw ht hy hn (trivial_alg hw ha) hu
  rw [he,mul_zero,zero_sub] at e
  have hc : IsAlgebraic K (p:E) := by simpa using (isAlgebraic_algebraMap (R := K) (A := E) (p:K))
  have eq := sec_value hw ht hn ((hc.mul ha |>.mul (Unused.algebraic_eval ha _)).neg)
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') ha') hs)) e
  rwa [h.vanish,sub_zero] at eq

end StanleyM3.HFT.Low
