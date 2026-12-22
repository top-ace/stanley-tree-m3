module
public import StanleyM3.HFT.Parity
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

def edge (P : K[X]) (u : E) := P.map (algebraMap K E) - C u

structure Two (f : E[X]) (u : E) (n : ℕ) (c : K) (P Q : K[X]) : Prop where
  nz : c ≠ 0
  pos : 0 < n
  dp : P.natDegree = n
  dq : Q.natDegree = n
  lp : P.leadingCoeff = c
  lq : Q.leadingCoeff = -c
  eq : f = C (algebraMap K E (-(c^2)⁻¹)) * (edge P u * edge Q u)

theorem edge_info (P : K[X]) (u : E) (hp : 0 < P.natDegree) :
    (edge P u).natDegree = P.natDegree ∧
    (edge P u).leadingCoeff = algebraMap K E P.leadingCoeff ∧ edge P u ≠ 0 := by
  have hd : (edge P u).natDegree = P.natDegree := by rw [edge,natDegree_sub_C,natDegree_map]
  refine ⟨hd,?_,ne_zero_of_natDegree_gt (hd.symm ▸ hp)⟩
  rw [edge,leadingCoeff_sub_of_degree_lt (degree_lt_degree (by rw [natDegree_C,natDegree_map]; exact hp)),
    leadingCoeff_map_of_injective (algebraMap K E).injective]

theorem assemble (hw : Place.Base K w) {f : E[X]} (hm : f.Monic)
    {T : ℕ → E} (hi : Index w f s z T) {P Q : K[X]}
    (hp : 0 < P.natDegree) (hd : f.natDegree = 2*P.natDegree)
    (hq : Q.natDegree = P.natDegree) (hl : Q.leadingCoeff = -P.leadingCoeff)
    (he : ∀ i, aeval (T i) P = u ∨ aeval (T i) Q = u) :
    Two f u P.natDegree P.leadingCoeff P Q := by
  have hn := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  refine ⟨hn,hp,rfl,hq,rfl,hl,?_⟩
  let g := C (algebraMap K E (-(P.leadingCoeff^2)⁻¹)) * (edge P u * edge Q u)
  have hne := (map_ne_zero_iff _ (algebraMap K E).injective).mpr hn
  obtain ⟨dp,lp,pn⟩ := edge_info P u hp
  obtain ⟨dq,lq,qn⟩ := edge_info Q u (hq.symm ▸ hp)
  have hg : g.Monic := by
    unfold g
    rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,
      lp,lq,hl,map_neg,map_neg,map_inv₀,map_pow]
    field_simp
  have dg : g.natDegree = f.natDegree := by
    have hn' : algebraMap K E (-(P.leadingCoeff^2)⁻¹) ≠ 0 := by
      rw [map_neg,map_inv₀,map_pow]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hne))
    unfold g
    rw [natDegree_C_mul hn',natDegree_mul pn qn,dp,dq,hq,hd,two_mul]
  change f = g
  apply sub_eq_zero.mp
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (hi.inject hw)
  · intro i
    rw [eval_sub,IsRoot.def.mp (hi.root i.val),eval_zero]
    unfold g edge
    simp only [eval_mul,eval_sub,eval_map,← aeval_def,eval_C]
    rcases he i.val with e|e <;> rw [e] <;> simp
  rw [Fintype.card_fin,natDegree_zero,max_eq_left (Nat.zero_le _)]
  exact High.den_bound hm hg rfl dg hi.degree

theorem two_factors [CharZero E] [CharZero K] [IsAlgClosed E]
    (hc : Cyclotomic K) (h : Shape A B j d)
    (all : ∀ t, (curve A B u v).IsRoot t → Parameter K u j t) :
    ∃ (n : ℕ) (c : K) (P Q : K[X]), j+d = 2*n ∧ n < j ∧ Two (curve A B u v) u n c P Q := by
  obtain ⟨hm,hd⟩ := h.monic u v
  have hp : (curve A B u v).degree ≠ 0 := by
    rw [degree_eq_natDegree hm.ne_zero,hd]
    exact_mod_cast (Nat.add_pos_left h.hj d).ne'
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root _ hp
  obtain ⟨ht,R,hr,hj,e⟩ := all s hs
  obtain ⟨W,hw,hl⟩ := infinity ht
  have hu : W.valuation u < W.valuation s ^ j := by
    rw [← e,hw.large hl (ne_zero_of_natDegree_gt hr)]
    exact pow_lt_pow_right₀ hl hj
  obtain ⟨z,T,hi⟩ := indexing hw h hl hu hs
  obtain ⟨P,Q,h₁,h₂,h₃,h₄,h₅,h₆⟩ := parity hc hw h hs hi hu all
  exact ⟨_,_,P,Q,h₃,h₂,assemble hw hm hi h₁ (hd.trans h₃) h₄ h₅ h₆⟩
end StanleyM3.HFT.Branch
