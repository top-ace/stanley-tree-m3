module
public import StanleyM3.HFT.Divisibility
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Monic division over arbitrary coefficient rings. Write V for the
inner indeterminate. Reduction modulo L(T) - V computes all b_i(V).
The second operation after reducing can be specialization or evaluation. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HFT
open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]

def divisor (l : A[X]) : A[X][X] := l.map C - C X
def column (l b : A[X]) (i : ℕ) : A[X] := ((b.map C) %ₘ divisor l).coeff i

variable {l : A[X]} [Nontrivial A]

theorem divisor_info (hm : l.Monic) (hd : 0 < l.natDegree) :
    (divisor l).Monic ∧ (divisor l).natDegree = l.natDegree := by
  have h : (C X : A[X][X]).natDegree < (l.map C).natDegree := by
    rw [natDegree_C, hm.natDegree_map]; exact hd
  exact ⟨(hm.map _).sub_of_left (degree_lt_degree h),
    (natDegree_sub_eq_left_of_natDegree_lt h).trans (hm.natDegree_map _)⟩

theorem column_low (hm : l.Monic) {b : A[X]} (hb : b.natDegree < l.natDegree) (i : ℕ) :
    column l b i = C (b.coeff i) := by
  obtain ⟨h,d⟩ := divisor_info hm (Nat.zero_le _ |>.trans_lt hb)
  have hlt : (b.map C).natDegree < (divisor l).natDegree :=
    d.symm ▸ (natDegree_map_le.trans_lt hb)
  rw [column, (modByMonic_eq_self_iff h).mpr (degree_lt_degree hlt), coeff_map]

theorem column_step (hm : l.Monic) (hd : 0 < l.natDegree) (a b : A[X]) (i : ℕ) :
    column l (a + l * b) i = column l a i + X * column l b i := by
  have h := (divisor_info hm hd).1
  have e : (divisor l) ∣ (l.map C * b.map C - C X * b.map C) := by
    rw [← sub_mul]; exact dvd_mul_right _ _
  simp only [column, Polynomial.map_add, Polynomial.map_mul, add_modByMonic,
    modByMonic_eq_of_dvd_sub h e, C_mul', smul_modByMonic, coeff_add]
  rw [smul_eq_C_mul, coeff_C_mul]

theorem column_rec (hm : l.Monic) (hd : 0 < l.natDegree) (b : A[X]) (i : ℕ) :
    column l b i = C ((b %ₘ l).coeff i) + X * column l (b /ₘ l) i := by
  have h1 : l ≠ 1 := by intro e; simp [e] at hd
  have h := column_step hm hd (b %ₘ l) (b /ₘ l) i
  rwa [modByMonic_add_div, column_low hm (natDegree_modByMonic_lt _ hm h1)] at h

theorem column_bound (hm : l.Monic) (hd : 0 < l.natDegree) (b : A[X])
    (q : ℕ) (h : b.natDegree < l.natDegree * (q+1)) (i : ℕ) :
    (column l b i).natDegree ≤ q := by
  induction q generalizing b with
  | zero =>
    simp only [zero_add, mul_one] at h
    simp [column_low hm h]
  | succ q ih =>
    rw [column_rec hm hd]
    apply natDegree_add_le_of_degree_le (by simp)
    have ht : (b /ₘ l).natDegree < l.natDegree * (q+1) := by
      rw [natDegree_divByMonic _ hm]
      rw [Nat.mul_succ l.natDegree (q+1)] at h
      have : 0 < l.natDegree * (q+1) := Nat.mul_pos hd (Nat.succ_pos q)
      omega
    apply natDegree_mul_le.trans
    rw [natDegree_X, Nat.add_comm]
    exact Nat.add_le_add_right (ih _ ht) _

theorem column_lead (hm : l.Monic) (b : A[X]) (q h : ℕ) (hh : h < l.natDegree)
    (he : b.natDegree = l.natDegree * q + h) :
    (column l b h).coeff q = b.leadingCoeff := by
  have hd : 0 < l.natDegree := by omega
  induction q generalizing b with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add] at he
    rw [column_low hm (he.trans_lt hh), ← he, coeff_natDegree, coeff_C_zero]
  | succ q ih =>
    rw [Nat.mul_succ] at he
    have hdeg : l.degree ≤ b.degree := by
      have hb : b ≠ 0 := by intro e; rw [e,natDegree_zero] at he; omega
      rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hb]
      exact_mod_cast (show l.natDegree ≤ b.natDegree by omega)
    rw [column_rec hm hd, coeff_add, coeff_X_mul, coeff_C, ite_eq_right (by omega), zero_add,
      ih (b /ₘ l) (by rw [natDegree_divByMonic _ hm]; omega),
      leadingCoeff_divByMonic_of_monic hm hdeg]

theorem column_map (hm : l.Monic) (hd : 0 < l.natDegree) (b : A[X]) (i : ℕ)
    (φ : A →+* B) : (column l b i).map φ = column (l.map φ) (b.map φ) i := by
  change mapRingHom φ _ = _
  unfold column
  rw [← coeff_map, map_modByMonic _ (divisor_info hm hd).1]
  simp only [divisor, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map,
    mapRingHom_comp_C, show mapRingHom φ X = X from Polynomial.map_X _]

theorem column_eval (hm : l.Monic) (hd : 0 < l.natDegree) (b : A[X]) (i : ℕ)
    (u : A) (h : l + C u ∣ b) : (column l b i).eval (-u) = 0 := by
  change evalRingHom (-u) _ = _
  unfold column
  rw [← coeff_map, map_modByMonic _ (divisor_info hm hd).1]
  have ev : (evalRingHom (-u)).comp C = RingHom.id A := by ext; simp
  simp only [divisor, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, ev,
    map_id, coe_evalRingHom, eval_X, map_neg, sub_neg_eq_add]
  have mm : (l + C u).Monic := hm.add_of_left (degree_lt_degree (by simpa using hd))
  rw [(modByMonic_eq_zero_iff_dvd mm).mpr h,coeff_zero]

variable {K F : Type} [CommRing K] [Nontrivial K] [CommRing F] [IsDomain F]

omit [Nontrivial A] [Nontrivial K] in
/-- Integral specialization without dividing by any coefficient. The
Sylvester determinant is taken at the *bounds* q,q, so only the first
column must retain its degree. This also handles a constant second column. -/
theorem lift_coprime (π : A →+* K) (inj : Function.Injective π) (φ : A →+* F)
    (a b : A[X]) (q : ℕ) (ha : a.natDegree ≤ q) (hb : b.natDegree ≤ q)
    (hl : (a.map φ).coeff q ≠ 0) (hc : IsCoprime (a.map φ) (b.map φ))
    (v : K) (ea : (a.map π).eval v = 0) (eb : (b.map π).eval v = 0) : False := by
  by_cases hq : q = 0
  · subst q
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ha)
    rw [e, Polynomial.map_C, eval_C] at ea
    have hz := inj (ea.trans (map_zero π).symm)
    rw [Polynomial.coeff_map,hz,map_zero] at hl
    exact hl rfl
  have h1 := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans ha) hl
  have h2 : (b.map φ).natDegree ≤ q := natDegree_map_le.trans hb
  have hr : (a.map φ).resultant (b.map φ) q q ≠ 0 := by
    let d := q - (b.map φ).natDegree
    have e : (b.map φ).natDegree + d = q := Nat.add_sub_of_le h2
    have hn := resultant_ne_zero _ _ hc
    rw [h1] at hn
    have e' := resultant_add_right_deg (a.map φ) (b.map φ) q _ d le_rfl
    rw [e] at e'
    rw [e']
    exact mul_ne_zero (pow_ne_zero _ hl) hn
  obtain ⟨u,w,_,_,huw⟩ := exists_mul_add_mul_eq_C_resultant a b ha hb (.inl hq)
  have he := congrArg (fun z : A[X] => (z.map π).eval v) huw
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_C,
    eval_add, eval_mul, ea, eb, zero_mul, add_zero] at he
  have hzero : a.resultant b q q = 0 := inj (he.symm.trans (map_zero π).symm)
  apply hr
  rw [resultant_map_map, hzero, map_zero]

theorem exclude_row (π : A →+* K) (inj : Function.Injective π) (φ : A →+* F)
    (hm : l.Monic) (hd : 0 < l.natDegree) (b : A[X]) (q i j : ℕ)
    (hb : b.natDegree < l.natDegree * (q+1))
    (hl : (column (l.map φ) (b.map φ) i).coeff q ≠ 0)
    (hc : IsCoprime (column (l.map φ) (b.map φ) i) (column (l.map φ) (b.map φ) j))
    (u : K) (ht : l.map π + C u ∣ b.map π) : False := by
  rw [← column_map hm hd] at hl
  rw [← column_map hm hd, ← column_map hm hd] at hc
  apply lift_coprime π inj φ _ _ q (column_bound hm hd b q hb i)
    (column_bound hm hd b q hb j) hl hc (-u)
  · rw [column_map hm hd]
    exact column_eval (hm.map π) (by rwa [hm.natDegree_map]) _ _ u ht
  · rw [column_map hm hd]
    exact column_eval (hm.map π) (by rwa [hm.natDegree_map]) _ _ u ht

end StanleyM3.HFT
