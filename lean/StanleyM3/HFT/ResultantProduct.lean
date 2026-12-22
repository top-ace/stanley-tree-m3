module
public import StanleyM3.HFT.RootMultiplicity

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

/-- Product estimate with a common denominator; also valid if a pair coincides. -/
theorem pair_bound {s : Multiset (E × E)} {c b : Γ}
    (h : ∀ z ∈ s, w (z.1-z.2) * c ≤ b) :
    w (s.map (fun z => z.1-z.2)).prod * c^s.card ≤ b^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,Multiset.card_cons,pow_succ,pow_succ,
      mul_comm _ c,mul_mul_mul_comm,mul_comm (b^s.card)]
    exact mul_le_mul (h z (by simp)) (ih fun z hz => h z (Multiset.mem_cons_of_mem hz))
      zero_le zero_le

theorem pair_submultiset {F G : E[X]} (hF : F.Monic) (hG : G.Monic)
    {s : Finset E} {f g : E → E} (hf : Set.InjOn f ↑s)
    (h : ∀ a ∈ s, F.IsRoot (f a) ∧ G.IsRoot (g a)) :
    s.val.map (fun a => (f a,g a)) ≤ F.roots ×ˢ G.roots := by
  have hd : (s.val.map (fun a => (f a,g a))).Nodup :=
    s.nodup.map_on (fun _ hx _ hy he => hf hx hy (congrArg Prod.fst he))
  apply (Multiset.le_iff_subset hd).mpr
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
  exact Multiset.mem_product.mpr ⟨(mem_roots hF.ne_zero).mpr (h a ha).1,
    (mem_roots hG.ne_zero).mpr (h a ha).2⟩

/-- Split out a submultiset of improved factors from the exact root product. -/
theorem split_estimate {s l : Multiset (E × E)} {T : Γ} {B : ℕ}
    (hl : l ≤ s) (h : ∀ z ∈ s, w (z.1-z.2) ≤ T^p)
    (h' : ∀ z ∈ l, w (z.1-z.2) * T^r ≤ T^(p+B)) :
    w (s.map (fun z => z.1-z.2)).prod * T^(r*l.card) ≤ T^(p*s.card+l.card*B) := by
  obtain ⟨m,rfl⟩ := Multiset.le_iff_exists_add.mp hl
  have hm := pair_bound (w:=w) (b:=T^p) (c:=1) (s:=m) (by
    intro z hz; rw [mul_one]; exact h z (by simp [hz]))
  rw [one_pow,mul_one] at hm
  rw [Multiset.map_add,Multiset.prod_add,map_mul,pow_mul,mul_right_comm,Multiset.card_add]
  apply (mul_le_mul (pair_bound h') hm zero_le zero_le).trans
  rw [← pow_mul,← pow_mul,← pow_add,show (p+B)*l.card+p*m.card =
      p*(l.card+m.card)+l.card*B by ring]


/-- The paper's product argument, without any nonzero assumption on the resultant.
Only the first coordinate must distinguish the improved pairs. -/
theorem resultant_vanish [IsAlgClosed E] {M D k B : ℕ}
    (hP : P.Monic) (hQ : Q.Monic) (hw : Place.Base K w) (ht : 1 < w t)
    (hd : Direction M D k p j) (hp : 0 < p) (hr : r = M*p)
    (hx : P.natDegree ≤ reverseCap k) (hy : Q.natDegree ≤ reverseCap k)
    (hb : B ≤ Bstar M k p j)
    (h : ∀ x ∈ (P.map (along K t)).roots, ∀ y ∈ (Q.map (along K t)).roots, w (x-y) ≤ w t^p)
    {s : Finset E} {f g : E → E} (hs : s.card = D) (hf : Set.InjOn f ↑s)
    (hm : ∀ a ∈ s, (P.map (along K t)).IsRoot (f a) ∧ (Q.map (along K t)).IsRoot (g a))
    (h' : ∀ a ∈ s, w (f a-g a) * w t^r ≤ w t^(p+B)) :
    P.resultant Q P.natDegree Q.natDegree = 0 := by
  have he := resultant_exponent_neg hd hp hr hx hy hb
  rw [mul_assoc,mul_sub,← add_sub_assoc,sub_neg] at he
  have hn : p*(P.natDegree*Q.natDegree)+D*B < r*D := by
    rw [mul_comm r]; exact_mod_cast he
  have hl := pair_submultiset (hP.map _) (hQ.map _) hf hm
  have H := split_estimate (p:=p) (r:=r) (B:=B) (T:=w t) (w:=w) hl
    (fun z hz => h z.1 (Multiset.mem_product.mp hz).1 z.2 (Multiset.mem_product.mp hz).2)
    (by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
      exact h' a ha)
  have hr' := resultant_eq_prod_roots_sub (P.map (along K t)) (Q.map (along K t)) (hP.map _)
    (hQ.map _) (IsAlgClosed.splits _) (IsAlgClosed.splits _)
  rw [← hr',Multiset.card_product,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,Multiset.card_map,
    show s.val.card = D from hs] at H
  simp only [hP.natDegree_map,hQ.natDegree_map,resultant_map_map] at H
  by_contra hne
  change w (aeval t (P.resultant Q P.natDegree Q.natDegree)) * _ ≤ _ at H
  rw [hw.large ht hne] at H
  exact (pow_lt_pow_right₀ ht hn).not_ge ((le_mul_of_one_le_left' (one_le_pow₀ ht.le)).trans H)

end StanleyM3.HFT.Low
