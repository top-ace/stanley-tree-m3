module
public import StanleyM3.HFT.ReverseBound

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

def Box (p n : ℕ) (P : K[X][X]) := ∀ i, P.coeff i ≠ 0 →
  (P.coeff i).natDegree + p*i ≤ n

def val₂ (P : K[X][X]) (t u : E) := (P.map (along K t)).eval u

theorem Reverse.vanish (h : Reverse K t u P) : val₂ P t u = 0 := by
  rw [val₂,h.eqn]
  exact rev_eval _ _ _

theorem Reverse.degree (h : Reverse K t u P) :
    P.natDegree = (minpoly K⟮t⟯ u).natDegree := by
  rw [← rev_degree,← h.eqn,h.monic.natDegree_map]

theorem coeff_radius (s : Multiset E) {c : Γ} (_hc : 1 ≤ c)
    (hs : ∀ t ∈ s, w t ≤ c) (i : ℕ) :
    w ((s.map (fun a => X - C a)).prod.coeff i) * c^i ≤ c^s.card := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,Polynomial.coeff_one,Multiset.card_zero]
    split <;> simp_all
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self ..)
    have h := ih fun t ht => hs t (Multiset.mem_cons_of_mem ht)
    rw [Multiset.map_cons,Multiset.prod_cons,mul_comm (X - C a),Multiset.card_cons,pow_succ]
    cases i with
    | zero =>
      rw [coeff_zero_eq_eval_zero,eval_mul,eval_sub,eval_X,eval_C,← coeff_zero_eq_eval_zero,
        zero_sub,map_mul,w.map_neg,mul_right_comm]
      exact mul_le_mul (h 0) ha zero_le zero_le
    | succ i =>
      rw [coeff_mul_X_sub_C,sub_eq_add_neg]
      apply (mul_le_mul_of_nonneg_right (w.map_add _ _) zero_le).trans
      rw [← max_mul_mul_right,w.map_neg,map_mul]
      apply max_le
      · rw [pow_succ,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h i) zero_le
      rw [mul_right_comm]
      exact mul_le_mul (h _) ha zero_le zero_le

theorem Reverse.box [IsAlgClosed E] (h : Reverse K t u P) (hc : Cap K t u p) :
    Box p (p*P.natDegree) P := by
  obtain ⟨W,hw,ht⟩ := infinity h.tr
  have hl := one_le_pow₀ ht.le (n := p)
  have hh (z) (hz : z ∈ (revPoly K t u).roots) : W.valuation z ≤ W.valuation t^p := by
    simpa only [max_eq_right hl] using rev_cap hw h.alg hc ((mem_roots (rev_monic h.alg).ne_zero).mp hz)
  intro i hi
  have e := coeff_radius _ hl hh i
  rw [← (IsAlgClosed.splits _).eq_prod_roots_of_monic (rev_monic h.alg),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,← h.eqn,h.monic.natDegree_map,coeff_map] at e
  change W.valuation (aeval t (P.coeff i)) * _ ≤ _ at e
  rw [hw.large ht hi,← pow_mul,← pow_mul,← pow_add] at e
  exact (pow_right_strictMono₀ ht).le_iff_le.mp e

end StanleyM3.HFT.Low
