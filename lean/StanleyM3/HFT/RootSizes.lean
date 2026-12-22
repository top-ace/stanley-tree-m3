module
public import StanleyM3.HFT.Places
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Place
variable {K E : Type} [Field K] [Field E] [Algebra K E] {t s u v : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

theorem bounded_coeff (s : Multiset E) (hs : ∀ t ∈ s, w t ≤ 1) (i : ℕ) :
    w ((s.map (fun a => X - C a)).prod.coeff i) ≤ 1 := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,Polynomial.coeff_one]
    split <;> simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self ..)
    have h := ih fun t ht => hs t (Multiset.mem_cons_of_mem ht)
    rw [Multiset.map_cons,Multiset.prod_cons,mul_comm]
    cases i with
    | zero =>
      rw [coeff_zero_eq_eval_zero,eval_mul,eval_sub,eval_X,eval_C,← coeff_zero_eq_eval_zero,zero_sub,map_mul,w.map_neg]
      exact (mul_le_of_le_one_right zero_le ha).trans (h 0)
    | succ i =>
      rw [coeff_mul_X_sub_C,sub_eq_add_neg]
      apply (w.map_add _ _).trans
      rw [w.map_neg,map_mul]
      exact max_le (h i) ((mul_le_of_le_one_right zero_le ha).trans (h _))

section
variable [IsAlgClosed E] {f : E[X]}

theorem large_root (hm : f.Monic) {i : ℕ} (h : 1 < w (f.coeff i)) :
    ∃ t, f.IsRoot t ∧ 1 < w t := by
  by_contra! he
  apply h.not_ge
  have hl : ∀ t ∈ f.roots, w t ≤ 1 := fun t ht => he t ((mem_roots hm.ne_zero).mp ht)
  rw [(IsAlgClosed.splits f).eq_prod_roots_of_monic hm]
  exact bounded_coeff _ hl _

theorem value_zero (hm : f.Monic) {c : Γ} (h : ∀ t, f.IsRoot t → w t = c) :
    w (f.eval 0) = c ^ f.natDegree := by
  have hl : ∀ t ∈ f.roots, w t = c := fun t ht => h t ((mem_roots hm.ne_zero).mp ht)
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots, hm.leadingCoeff,one_mul,
    (IsAlgClosed.splits f).natDegree_eq_card_roots]
  generalize f.roots = s at *
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,zero_sub,w.map_neg,
      hl _ (Multiset.mem_cons_self ..), ih (fun t ht => hl t (Multiset.mem_cons_of_mem ht)),
      Multiset.card_cons,pow_succ']

end
variable {A B : K[X]} {j d : ℕ}

/-- A single maximal polynomial of the translated family. -/
def curve (A B : K[X]) (u v : E) :=
  A.map (algebraMap K E) + C u * B.map (algebraMap K E) + C v

structure Shape (A B : K[X]) (j d : ℕ) : Prop where
  hj : 0 < j
  hd : 0 < d
  ma : A.Monic
  mb : B.Monic
  da : A.natDegree = j+d
  db : B.natDegree = d

theorem curve_eval : (curve A B u v).eval t = aeval t A + u * aeval t B + v := by
  simp only [curve,eval_add,eval_mul,eval_C,aeval_def,eval_map]

theorem root_equation (e : (curve A B u v).IsRoot t) :
    v = -(aeval t A + u * aeval t B) :=
  eq_neg_of_add_eq_zero_right (curve_eval.symm.trans e)

theorem Shape.monic (h : Shape A B j d) (u v : E) :
    (curve A B u v).Monic ∧ (curve A B u v).natDegree = j+d := by
  have he : (A.map (algebraMap K E)).natDegree = j+d := (h.ma.natDegree_map _).trans h.da
  have hb := natDegree_C_mul_le u (B.map (algebraMap K E))
  rw [h.mb.natDegree_map,h.db] at hb
  have h₁ := degree_lt_degree (hb.trans_lt (show d < (A.map (algebraMap K E)).natDegree by
    rw [he]; exact Nat.lt_add_of_pos_left h.hj))
  have h₂ := (natDegree_add_eq_left_of_degree_lt h₁).trans he
  have h₃ := degree_lt_degree (show (C v).natDegree <
    (A.map (algebraMap K E) + C u * B.map (algebraMap K E)).natDegree by
    rw [natDegree_C,h₂]; exact Nat.add_pos_left h.hj _)
  exact ⟨((h.ma.map _).add_of_left h₁).add_of_left h₃,
    (natDegree_add_eq_left_of_degree_lt h₃).trans h₂⟩

theorem Shape.coeff_large (h : Shape A B j d) (b : Base K w) (hu : 1 < w u) (v : E) :
    1 < w ((curve A B u v).coeff d) := by
  rw [curve,coeff_add,coeff_add,coeff_C_mul,coeff_C,ite_eq_right h.hd.ne',add_zero,
    coeff_map, coeff_map, ← h.db, ← leadingCoeff,h.mb.leadingCoeff,map_one,mul_one,
    w.map_add_eq_of_lt_right ((b _).trans_lt hu)]
  exact hu

theorem Shape.growth (h : Shape A B j d) (b : Base K w)
    (ht : (curve A B u v).IsRoot t) (hl : 1 < w t) (hu : w u < w t^j) :
    w v = w t^(j+d) := by
  rw [root_equation ht,w.map_neg,w.map_add_eq_of_lt_left,
    b.large hl h.ma.ne_zero,h.da]
  rw [b.large hl h.ma.ne_zero,h.da,map_mul,b.large hl h.mb.ne_zero,h.db,pow_add]
  exact mul_lt_mul_of_pos_right hu (pow_pos (zero_lt_one.trans hl) _)

theorem Shape.cancellation (h : Shape A B j d) {R : K[X]}
    (hr : R.natDegree = j) (hc : R.leadingCoeff = -1) :
    (A + R * B).natDegree < j+d := by
  have hn : R ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hc]; simp)
  have hd : (R*B).natDegree = j+d := by rw [natDegree_mul hn h.mb.ne_zero,hr,h.db]
  have hi := natDegree_add_le A (R*B)
  rw [hd,h.da,max_self] at hi
  apply hi.lt_of_ne
  intro e
  have ha : (A + R*B).coeff (j+d) ≠ 0 := by
    rw [← e,← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by rw [e]; exact Nat.add_pos_left h.hj _))
  apply ha
  rw [coeff_add,show A.coeff (j+d) = 1 by rw [← h.da, ← leadingCoeff,h.ma.leadingCoeff],
    ← hd,← leadingCoeff,leadingCoeff_mul,hc,h.mb.leadingCoeff]
  simp

theorem Shape.drop (h : Shape A B j d) (b : Base K w)
    (ht : (curve A B u v).IsRoot t) (hl : 1 < w t)
    {R : K[X]} (hr : R.natDegree = j) (hc : R.leadingCoeff = -1)
    (he : aeval t R = u) : w v < w t^(j+d) := by
  rw [root_equation ht,w.map_neg,← he,← map_mul,← map_add]
  by_cases hn : A + R*B = 0
  · rw [hn,map_zero,map_zero]
    exact pow_pos (zero_lt_one.trans hl) _
  rw [b.large hl hn]
  exact pow_lt_pow_right₀ hl (h.cancellation hr hc)

end StanleyM3.HFT.Place
