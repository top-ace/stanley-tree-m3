module
public import StanleyM3.HFT.Trace
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

theorem low_A (j : ℕ) (y : RTree) : LowPoly j (A j y) := by
  unfold LowPoly A
  rw [Polynomial.map_map,show (cut (j-1)).toRingHom.comp (cut (j-1)).toRingHom =
      (cut (j-1)).toRingHom from RingHom.ext (cut_nested le_rfl)]

theorem silence (hs : Short j y) (hb : y.order < 2*j) (i : ℕ) (hi : j ≤ i) :
    cut (j-1) (y.L.coeff i) = y.L.coeff i := by
  · rcases shape y j with hm|⟨z,v,h⟩
    · exact cut_coeff (short_missing hs hm) i
    have he := congrArg (fun f : R[X] => f.coeff i) (split_core h hb)
    have := upper_order h
    rw [coeff_add,core,coeff_map,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (p := v.L) (by rw [L_degree]; omega),mul_zero,add_zero] at he
    exact he.symm

theorem high_coeff (hs : Short j y) (hb : y.order < 2*j) (i : ℕ) (hi : j ≤ i) :
    (A j y).coeff i = y.L.coeff i := by
  have hn : i ≠ 0 := by omega
  rw [A,coeff_map,D_eq,coeff_add,coeff_C,ite_eq_right hn,add_zero]
  exact silence hs hb i hi

theorem num_le (ht : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    (A j x - A j y).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hn : i ≠ 0 := by omega
  simp only [A,coeff_sub,coeff_map,D_eq,coeff_add,coeff_C,hn,↓reduceIte,ht i hi,sub_self]

theorem aug_A (j : ℕ) (x : RTree) : (A j x).map aug = X^x.order := by
  rw [A,Polynomial.map_map,show aug.comp (cut (j-1)).toRingHom = aug from
    RingHom.ext (aug_cut _),aug_D]

theorem aug_theta (h : j < y.order) : aug (theta j y) = 0 := by
  rw [theta,← coeff_map aug,aug_L,coeff_X_pow,ite_eq_right h.ne]

theorem low_theta (hs : Short j y) (hb : y.order < 2*j) : LowPoly j (C (theta j y)) := by
  unfold LowPoly
  rw [Polynomial.map_C]
  exact congrArg C (silence hs hb j le_rfl)

/-- A factor in the matching product is either constant in u with
nonzero numerator, or has one of the two admissible degrees. -/
def Candidate (j : ℕ) (N Q : R[X]) :=
  (LowPoly j N ∧ N ≠ 0 ∧ Q = 0) ∨ Ratio j N Q

theorem constant_den (hn : LowPoly j N) (hq : LowPoly j Q)
    (hd : N.natDegree ≤ j) (he : Q.natDegree = 0)
    (hc : N.coeff j = -Q.leadingCoeff) (hz : Q = 0 → N ≠ 0) : Candidate j N Q := by
  by_cases h : Q = 0
  · exact Or.inl ⟨hn,hz h,h⟩
  right
  refine ⟨hn,hq,h,by simpa [he] using hd,1,?_,by simp⟩
  simpa [he] using hc

theorem present_ratio (hs : Short j x) (hm : Missing j x) (hx : x.order = r)
    (hy : y.order = r) (hsy : Short j y) (h : WithChild j y z v) (hb : r < 2*j)
    (ht : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    Ratio j (A j x - A j y) (v.D + (C (theta j y) - C (theta j x))) := by
  let W := C (theta j y) - C (theta j x)
  have hv := upper_order h
  have hp := v.order_pos
  have hw : W.natDegree = 0 := by unfold W; rw [← map_sub,natDegree_C]
  have hq : (v.D+W).natDegree = v.order := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [D_degree,hw]; omega),D_degree]
  have hn : v.D + W ≠ 0 := by intro e; rw [e,natDegree_zero] at hq; omega
  have hn' := num_le ht
  have h0 := linear_gap hs hm hx hy h hb
  refine ⟨(low_A _ _).sub (low_A _ _),?_,hn,?_,0,?_,?_⟩
  · exact LowPoly.add (cut_tree (by omega : v.order ≤ j-1))
      ((low_theta hsy (by omega)).sub (low_theta hs (by omega)))
  · omega
  · rw [coeff_eq_zero_of_natDegree_lt (by change _ < j + (v.D+W).natDegree; omega)]
    simp
  · intro _
    change Gap _ (v.D+W)
    constructor
    · rw [Polynomial.map_sub,aug_A,aug_A,hx,hy,sub_self]
    · unfold W at *
      rw [hq,Polynomial.map_add,aug_D,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_C,
        aug_theta (by omega),aug_theta (by omega),sub_self,add_zero]
    · rw [h0.1]; exact zero_lt_one
    · rw [hq,show v.order = r-j by omega]; exact h0.2


theorem translated_same (hx : x.order = r) (hy : y.order = r)
    (ht : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    translated r j y = translated r j x := by
  unfold translated
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  rw [← core_coeff hy hu.le,← core_coeff hx hu.le,ht i hl]

theorem missing_pair (hs : Short j x) (hm : Missing j x) (hx : x.order = r)
    (hy : y.order = r) (hsy : Short j y) (hmy : Missing j y) (hne : y ≠ x)
    (hj : j < r) (hb : r < 2*j)
    (ht : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    Candidate j (A j x - A j y) (C (theta j y) - C (theta j x)) := by
  apply constant_den ((low_A _ _).sub (low_A _ _))
    ((low_theta hsy (by omega)).sub (low_theta hs (by omega))) (num_le ht)
  · rw [← map_sub,natDegree_C]
  · rw [coeff_sub,high_coeff hs (by omega) _ le_rfl,high_coeff hsy (by omega) _ le_rfl,
      ← map_sub,leadingCoeff_C,neg_sub]; rfl
  · intro he hn
    have hD : y.D = x.D := by
      rw [missing_form hsy (by omega) (by omega) hmy,missing_form hs (by omega) (by omega) hm,
        sub_eq_zero.mp hn,sub_eq_zero.mp he,hx,hy,translated_same hx hy ht]
    have hU := congrArg (fun P : R[X] => P.coeff 0) hD
    simp only [D_eq,coeff_add,core_zero,coeff_C_zero,zero_add] at hU
    rw [D_eq,D_eq,hU] at hD
    exact hne (core_inj (hy.trans hx.symm) (add_right_cancel hD))

theorem smaller_pair (hy : y.order ≤ j) :
    ∃ N Q, Candidate j N Q ∧ y.D = C (p j)*Q - N := by
  rcases hy.eq_or_lt with h|h
  · refine ⟨-A j y,1,?_,?_⟩
    · apply constant_den
      · exact by unfold LowPoly; rw [Polynomial.map_neg,show _ = _ from low_A j y]
      · exact Polynomial.map_one _
      · rw [natDegree_neg,deg_A,h]
      · exact natDegree_one
      · have he := (monic_A j y).coeff_natDegree
        rw [(deg_A j y).trans h] at he
        rw [coeff_neg,leadingCoeff_one,he]
      · simp
    · rw [remove_top h,mul_one,sub_neg_eq_add,add_comm]
  · refine ⟨-y.D,0,Or.inl ⟨?_,neg_ne_zero.mpr y.D_monic.ne_zero,rfl⟩,by simp⟩
    unfold LowPoly
    rw [Polynomial.map_neg,cut_tree (Nat.le_sub_one_of_lt h)]

theorem matching_pair (hs : Short j x) (hm : Missing j x) (hx : x.order = r)
    (hj : j < r) (hb : r < 2*j) (hne : y ≠ x)
    (hy : y.order = r ∧ Short j y ∧ (∀ i, j < i → y.L.coeff i = x.L.coeff i) ∨ y.order ≤ j) :
    ∃ N Q, Candidate j N Q ∧
      (if y.order = r then y.D-x.D else y.D) = C (p j)*Q - N := by
  rcases hy with ⟨ho,hsy,ht⟩|h
  · rw [ite_eq_left ho]
    rcases shape y j with hmy|⟨z,v,h⟩
    · refine ⟨_,_,missing_pair hs hm hx ho hsy hmy hne hj hb ht,?_⟩
      rw [missing_form hs (by omega) (by omega) hm,
        missing_form hsy (by omega) (by omega) hmy,hx,ho,translated_same hx ho ht]
      ring
    · refine ⟨_,_,Or.inr (present_ratio hs hm hx ho hsy h hb ht),?_⟩
      rw [missing_form hs (by omega) (by omega) hm,child_form hsy h (by omega),
        hx,ho,translated_same hx ho ht]
      ring
  · rw [ite_eq_right (by omega : y.order ≠ r)]
    exact smaller_pair h

end StanleyM3.HFT.High
