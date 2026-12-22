module
public import StanleyM3.HFT.DegreeTest

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

/-- A fraction-free elimination in u. With a single excess degree, two
successive leading coefficients suffice to drop below the direction degree. -/
theorem eliminate_one (hP : P.Monic) (hd : P.natDegree = d+1)
    (hR : Q.natDegree ≤ d) (hd' : 1 < d) (hb : Box p (p*(d+1)) P) (hr : Box p (p*(d+1)) Q)
    (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a)
    (hu : w (u-a*t^p) < w t^p) (hv : w u = w t^p) (he : val₂ P t u = 0)
    (he' : w (val₂ Q t u) * w t^(p*2) < 1) (heq : (minpoly K a).natDegree = d) :
    val₂ Q t u = 0 := by
  have hl := lt_of_le_of_lt (le_mul_of_one_le_right zero_le (one_le_pow₀ ht.le)) he'
  by_cases hz : Q = 0
  · simp [hz,val₂]
  have hq : Q.natDegree = d := hR.eq_or_lt.resolve_right
    (fun h => hz (detect hw ht ha hu hl (h.trans_eq heq.symm)))
  let A := Q.coeff d
  have hA : A ≠ 0 := by unfold A; rw [← hq,← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hz
  let S := C A * P - X * Q
  let B := S.coeff d
  have hs : S.natDegree ≤ d := by
    apply cancel_top ((natDegree_C_mul_le _ _).trans hd.le)
      (by rw [natDegree_X_mul hz,hq])
    rw [coeff_C_mul,coeff_X_mul,show P.coeff (d+1) = 1 by rw [← hd,hP.coeff_natDegree],mul_one]
  have h₁ : A.natDegree ≤ p := by
    have h := box_coeff hr d (by omega)
    rw [Nat.mul_add,mul_one] at h
    unfold A
    omega
  have h₂ : B.natDegree ≤ p*2 := by
    unfold B S
    rw [coeff_sub,coeff_C_mul]
    apply (natDegree_sub_le _ _).trans
    have h := box_coeff hb d (by omega)
    rw [Nat.mul_add,mul_one] at h
    apply max_le (natDegree_mul_le.trans (by omega))
    have e := box_coeff hr (d-1) (by omega)
    rw [Nat.mul_add,mul_one,Nat.mul_sub,mul_one] at e
    rw [show d = (d-1)+1 by omega,coeff_X_mul]
    omega
  let R := C A*S - C B*Q
  have hdR : R.natDegree < (minpoly K a).natDegree := by
    have h : R.natDegree ≤ d-1 := by
      apply cancel_top ((natDegree_C_mul_le _ _).trans (hs.trans (by omega)))
        ((natDegree_C_mul_le _ _).trans (hR.trans (by omega)))
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d),coeff_C_mul,coeff_C_mul]
      exact mul_comm _ _
    omega
  have hval : val₂ R t u = -(aeval t A*u+aeval t B)*val₂ Q t u := by
    unfold R S
    rw [val_sub,val_C_mul,val_C_mul,val_sub,val_C_mul,val_X_mul,he]
    ring
  have hr' : w (val₂ R t u) < 1 := by
    rw [hval,map_mul,w.map_neg,mul_comm]
    apply lt_of_le_of_lt _ he'
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply (w.map_add _ _).trans
    rw [map_mul,hv]
    refine max_le ?_ (eval_bound hw ht h₂)
    rw [mul_two,pow_add]
    exact mul_le_mul_of_nonneg_right (eval_bound hw ht h₁) zero_le
  have e := detect hw ht ha hu hr' hdR
  rw [e,show val₂ (0:K[X][X]) t u = 0 by simp [val₂]] at hval
  apply (mul_eq_zero.mp hval.symm).resolve_left
  rw [neg_eq_zero]
  intro bad
  let L := C A*X+C B
  have hL : val₂ L t u = 0 := by
    unfold L val₂
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      Polynomial.map_C,eval_add,eval_mul,eval_C,eval_C,eval_X]
    exact bad
  have hL' : L.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hh := detect hw ht ha hu (by rw [hL,map_zero]; exact zero_lt_one)
    ((hL'.trans_lt hd').trans_eq heq.symm)
  have hi : L.coeff 1 = A := by simp [L,coeff_C]
  exact hA (by rw [← hi,hh,coeff_zero])


def slack (p d n : ℕ) := if d = n then 0 else p*2

theorem eliminate_near (hP : P.Monic) (hQ : Q.Monic) (hd : P.natDegree ≤ n)
    (hd' : Q.natDegree ≤ n) (hn : d ≤ n) (hn' : n ≤ d+1) (hdd : 1 < d)
    (hb : Box p (p*P.natDegree) P) (hr : Box p (p*Q.natDegree) Q)
    (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a)
    (hu : w (u-a*t^p) < w t^p) (hv : w u = w t^p) (he : val₂ P t u = 0)
    (he' : w (val₂ Q t u) * w t^(p*(n-Q.natDegree)+slack p d n) < 1)
    (heq : (minpoly K a).natDegree = d) : val₂ Q t u = 0 := by
  obtain ⟨F,hF,hf,bf,ef⟩ := pad (E := E) hP hd hb
  obtain ⟨G,hG,hg,bg,eg⟩ := pad (E := E) hQ hd' hr
  have h₀ : val₂ F t u = 0 := by rw [ef,he,mul_zero]
  have hh : val₂ (G-F) t u = u^(n-Q.natDegree)*val₂ Q t u := by rw [val_sub,h₀,sub_zero,eg]
  have hs : w (val₂ (G-F) t u)*w t^slack p d n < 1 := by
    rw [hh,map_mul,map_pow,hv,mul_comm _ (w (val₂ Q t u)),mul_assoc,← pow_mul,← pow_add]
    exact he'
  have hR := cancel_monic hF hG hf hg (by omega)
  suffices h : val₂ (G-F) t u = 0 by
    rw [hh] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (w.pos_iff.mp (hv.symm ▸
      pow_pos (zero_lt_one.trans ht) p)))
  rcases hn.eq_or_lt with e|e
  · rw [slack,ite_eq_left e,pow_zero,mul_one] at hs
    rw [detect hw ht ha hu hs (by omega)]
    simp [val₂]
  have h : n = d+1 := by omega
  rw [h] at hs hf hR bf bg
  rw [slack,ite_eq_right (by omega : d ≠ d+1)] at hs
  exact eliminate_one hF hf (by omega) hdd bf (bg.sub bf) hw ht ha hu hv h₀ hs heq

end StanleyM3.HFT.Low
