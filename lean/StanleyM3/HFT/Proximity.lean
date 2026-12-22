module
public import StanleyM3.HFT.SmallPartners
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

theorem trivial_alg (h : Place.Base K w) (ha : IsAlgebraic K a) : w a ≤ 1 := by
  by_contra! hl
  obtain ⟨P,hp,he⟩ := ha
  have e := h.large hl hp
  rw [he,map_zero] at e
  exact (pow_pos (zero_lt_one.trans hl) _).ne e

theorem unit_alg (h : Place.Base K w) (ha : IsAlgebraic K a) (hn : a ≠ 0) : w a = 1 := by
  have hi := trivial_alg h ha.inv
  rw [map_inv₀,inv_le_one₀ (w.pos_iff.mpr hn)] at hi
  exact le_antisymm (trivial_alg h ha) hi

theorem near_chain {c : Γ} (ha : w (a-b) < c) (hb : w (b-z) < c) :
    w (a-z) < c := by
  rw [← sub_add_sub_cancel a b z]
  exact (w.map_add _ _).trans_lt (max_lt ha hb)

theorem near_scale (hu : w z = 1) {c : Γ} (h : w (a-b) < c) :
    w (z*a-z*b) < c := by rwa [← mul_sub,map_mul,hu,one_mul]

theorem near_value (ht : w (a-b) < w b) : w a = w b := w.map_eq_of_sub_lt ht

theorem near_pow (ht : w (a-b) < w b) (n : ℕ) :
    w (a^n-b^n) < w b ^ n := by
  have hb : 0 < w b := zero_le.trans_lt ht
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a^(n+1)-b^(n+1) = a*(a^n-b^n)+(a-b)*b^n by ring,pow_succ']
    apply (w.map_add _ _).trans_lt
    rw [map_mul,map_mul,map_pow,near_value ht]
    exact max_lt (mul_lt_mul_of_pos_left ih hb) (mul_lt_mul_of_pos_right ht (pow_pos hb _))

theorem prod_lower (w : Valuation E Γ) (l : Multiset E) (a : E) (c : Γ)
    (h : ∀ y ∈ l, c ≤ w (a-y)) :
    c^l.card ≤ w (l.map (fun y => a-y)).prod := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons y l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul (h y (Multiset.mem_cons_self ..))
      (ih (fun _ hy => h _ (Multiset.mem_cons_of_mem hy))) zero_le zero_le

theorem prod_upper (w : Valuation E Γ) (l : Multiset E) (a : E) (c : Γ)
    (h : ∀ y ∈ l, w (a-y) ≤ c) :
    w (l.map (fun y => a-y)).prod ≤ c^l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons y l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul (h y (Multiset.mem_cons_self ..))
      (ih (fun _ hy => h _ (Multiset.mem_cons_of_mem hy))) zero_le zero_le

variable [IsAlgClosed E] {f : E[X]} {c : Γ}

theorem near_root (hm : f.Monic) (h : w (f.eval a) < c^f.natDegree) :
    ∃ y, f.IsRoot y ∧ w (a-y) < c := by
  by_contra! he
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots,hm.leadingCoeff,one_mul,
    (IsAlgClosed.splits f).natDegree_eq_card_roots] at h
  exact h.not_ge (prod_lower w _ _ _ fun y hy => he y ((mem_roots hm.ne_zero).mp hy))

theorem near_eval (hm : f.Monic) (ht : f.IsRoot t) (ha : w (a-t) < c)
    (hu : ∀ y, f.IsRoot y → w (a-y) ≤ c) :
    w (f.eval a) < c^f.natDegree := by
  have hl : ∀ y ∈ f.roots, w (a-y) ≤ c := fun y hy => hu y ((mem_roots hm.ne_zero).mp hy)
  obtain ⟨l,he⟩ := Multiset.exists_cons_of_mem ((mem_roots hm.ne_zero).mpr ht)
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots,hm.leadingCoeff,one_mul,
    (IsAlgClosed.splits f).natDegree_eq_card_roots,he,Multiset.map_cons,Multiset.prod_cons,
    map_mul,Multiset.card_cons,pow_succ']
  rw [he] at hl
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (prod_upper w l a c
    (fun _ hy => hl _ (Multiset.mem_cons_of_mem hy))) zero_le)
      (mul_lt_mul_of_pos_right ha (pow_pos (zero_le.trans_lt ha) _))
end StanleyM3.HFT.Branch
