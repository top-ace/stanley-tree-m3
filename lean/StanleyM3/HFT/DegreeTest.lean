module
public import StanleyM3.HFT.DeltaEstimate

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem highest (p : ℕ) (hn : P ≠ 0) : ∃ n, Box p n P ∧ roof p n P ≠ 0 := by
  let g := fun i => (P.coeff i).natDegree + p*i
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ g (support_nonempty.mpr hn)
  have hb : Box p (g i) P := fun b h => hm b (mem_support_iff.mpr h)
  have hne : roof p (g i) P ≠ 0 := by
    intro e
    have h := roof_coeff p (g i) P i
    rw [e,coeff_zero,show g i - p*i = (P.coeff i).natDegree from Nat.add_sub_cancel ..,
      ← leadingCoeff] at h
    exact leadingCoeff_ne_zero.mpr (mem_support_iff.mp hi) h.symm
  exact ⟨_,hb,hne⟩

theorem exact_box (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a)
    (hu : w (u-a*t^p) < w t^p) (he : val₂ P t u = 0) (hm : P.Monic)
    (hd : P.natDegree ≤ (minpoly K a).natDegree) :
    P.natDegree = (minpoly K a).natDegree ∧ Box p (p*P.natDegree) P := by
  obtain ⟨n,hb,hne⟩ := highest p hm.ne_zero
  have hz := hb.zero_top hw ht ha hu (by rw [he,map_zero]; exact pow_pos (zero_lt_one.trans ht) n)
  have hd' := natDegree_le_of_dvd (minpoly.dvd K a hz) hne
  have heq := le_antisymm (roof_bound p n P) (hd.trans hd')
  have hl := leadingCoeff_ne_zero.mpr hne
  rw [leadingCoeff,heq,roof_coeff,hm.coeff_natDegree,coeff_one] at hl
  have hw' := hb P.natDegree (by rw [hm.coeff_natDegree]; exact one_ne_zero)
  have hnk : n = p*P.natDegree := by split at hl <;> simp_all only [ne_eq,not_true_eq_false]; omega
  exact ⟨hd.antisymm (hd'.trans (roof_bound ..)),hnk ▸ hb⟩

theorem val_sub (P Q : K[X][X]) (t u : E) :
    val₂ (P-Q) t u = val₂ P t u - val₂ Q t u := by rw [val₂,val₂,val₂,Polynomial.map_sub,eval_sub]

theorem val_C_mul (A : K[X]) (P : K[X][X]) (t u : E) :
    val₂ (C A*P) t u = aeval t A * val₂ P t u := by
  rw [val₂,val₂,Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C]; rfl

theorem val_X_mul (P : K[X][X]) (t u : E) :
    val₂ (X*P) t u = u*val₂ P t u := by
  rw [val₂,val₂,Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_X]

theorem cancel_top {A B : K[X][X]} (ha : A.natDegree ≤ d+1)
    (hb : B.natDegree ≤ d+1) (he : A.coeff (d+1) = B.coeff (d+1)) :
    (A-B).natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeff_sub]
  rcases (show d+1 ≤ i from hi).eq_or_lt with h|h
  · rw [← h,he,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (ha.trans_lt h),coeff_eq_zero_of_natDegree_lt (hb.trans_lt h),
    sub_self]

theorem cancel_monic (hP : P.Monic) (hQ : Q.Monic)
    (hd : P.natDegree = d) (he : Q.natDegree = d) (hp : 0 < d) :
    (Q-P).natDegree < d := by
  cases d with
  | zero => omega
  | succ d =>
    exact Nat.lt_succ_of_le (cancel_top he.le hd.le (by
      rw [← he,hQ.coeff_natDegree,he,← hd,hP.coeff_natDegree]))

theorem box_coeff (h : Box p (p*(d+1)) P) (i : ℕ) (hi : i ≤ d+1) :
    (P.coeff i).natDegree + p*i ≤ p*(d+1) := by
  by_cases hz : P.coeff i = 0
  · rw [hz,natDegree_zero,zero_add]; exact Nat.mul_le_mul_left _ hi
  exact h i hz

theorem eval_bound (hw : Place.Base K w) (ht : 1 < w t) {F : K[X]} (hd : F.natDegree ≤ d) :
    w (aeval t F) ≤ w t^d := by
  by_cases hz : F = 0
  · rw [hz,map_zero,map_zero]; exact zero_le
  rw [hw.large ht hz]
  exact pow_le_pow_right₀ ht.le hd


theorem Box.sub (h : Box p n P) (h' : Box p n Q) : Box p n (P-Q) := by
  intro i hi
  rw [coeff_sub] at *
  by_cases hP : P.coeff i = 0
  · rw [hP,zero_sub,natDegree_neg]
    exact h' i (fun e => hi (by rw [hP,e,sub_zero]))
  by_cases hQ : Q.coeff i = 0
  · rw [hQ,sub_zero]; exact h i hP
  exact (Nat.add_le_add_right (natDegree_sub_le ..) _).trans
    (by have := h i hP; have := h' i hQ; omega)

theorem pad (hP : P.Monic) (hd : P.natDegree ≤ n) (hb : Box p (p*P.natDegree) P) :
    ∃ Q : K[X][X], Q.Monic ∧ Q.natDegree = n ∧ Box p (p*n) Q ∧
      ∀ t u : E, val₂ Q t u = u^(n-P.natDegree) * val₂ P t u := by
  let i := n-P.natDegree
  refine ⟨X^i*P,(monic_X_pow _).mul hP,?_,?_,?_⟩
  · rw [natDegree_mul (monic_X_pow i).ne_zero hP.ne_zero,natDegree_X_pow]
    exact Nat.sub_add_cancel hd
  · intro b he
    rw [coeff_X_pow_mul'] at he ⊢
    split at he
    · next hl =>
      rw [ite_eq_left hl]
      have h := Nat.add_le_add_right (hb _ he) (p*i)
      rw [add_assoc,← Nat.left_distrib,← Nat.left_distrib,Nat.sub_add_cancel hl,
        show P.natDegree+i = n by unfold i; omega] at h
      exact h
    exact (he rfl).elim
  intro t u
  rw [val₂,val₂,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_pow,eval_X]

end StanleyM3.HFT.Low
