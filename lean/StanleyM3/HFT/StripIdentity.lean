module
public import StanleyM3.HFT.TopComparison
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

def groupD (s : Multiset RTree) := (s.map D).prod

theorem group_low (h : ∀ z ∈ s, z.order = j) : LowPoly (j+1) (groupD s) := by
  unfold LowPoly groupD
  exact mapped_prod _ (fun _ hz => low_whole (h _ hz))

theorem group_top (h : ∀ z ∈ s, z.order = j) :
    ((groupD s).map barR).eval 1 = ((1+X)^j)^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [groupD]
  | cons z s ih =>
    unfold groupD at *
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,eval_mul,
      ih (fun _ hz => h _ (Multiset.mem_cons_of_mem hz)),Multiset.card_cons,pow_succ']
    exact congrArg (· * _) ((barred_values z).1.trans (by rw [h _ (Multiset.mem_cons_self ..)]))

def strip0 (F : R[X]) := F - C (F.coeff 0)

theorem strip_ne (hne : s ≠ 0) (h : ∀ z ∈ s, z.order = j) :
    ((strip0 (groupD s)).map barR).eval 1 ≠ 0 := by
  rw [strip0,Polynomial.map_sub,Polynomial.map_C,eval_sub,eval_C,group_top h]
  intro e
  have h0 := congrArg (eval (0:ℚ)) (sub_eq_zero.mp e)
  have hp := total_pos hne
  rw [eval_pow,eval_pow,eval_add,eval_one,eval_X,add_zero,one_pow,one_pow,
    ← coeff_zero_eq_eval_zero,bar_zero,← coeff_map aug,groupD,aug_forest,coeff_X_pow,
    ite_eq_right hp.ne] at h0
  exact one_ne_zero h0

theorem group_injective (e : (groupD s).map barR = (groupD l).map barR) : s = l := by
  have hs : stripped (node s) = stripped (node l) := by
    rw [stripped,stripped,L_eq,L_eq,children_node,children_node,Polynomial.map_mul,
      Polynomial.map_mul,show (s.map D).prod.map barR = _ from e]
    rfl
  have he : barred (node s) = barred (node l) := by
    rw [barred_eq,barred_eq,bar_completion,bar_completion,hs]
  simpa only [children_node] using congrArg children (barred_injective he)

omit [CharZero E] in
theorem strip_impossible (hi : Independent π r) (hj : j < r)
    (hs : ∀ z ∈ s, z.order = j) (hl : ∀ z ∈ l, z.order = j)
    (hn : l ≠ 0) (hc : s.card = l.card) (hv : Short (j-1) v)
    {c : E} (h0 : c ≠ 0)
    (he : (v.L * (groupD s - groupD l)).map π = C c * (strip0 (groupD l)).map π) : False := by
  have hh : LowPoly (j+1) (strip0 (groupD l)) := by
    apply (group_low hl).sub
    unfold LowPoly
    rw [Polynomial.map_C]
    exact congrArg C ((group_low hl).coeff 0)
  have hne := strip_ne hn hl
  have hne' : (strip0 (groupD l)).map barR ≠ 0 := fun e => hne (by rw [e,eval_zero])
  have hvs : Short j v := fun _ h => (hv _ h).trans (Nat.sub_le _ _)
  obtain ⟨a,b,ha,hab⟩ := specialize_scalar hi hj
    ((low_core hvs).mul ((group_low hs).sub (group_low hl))) hh he hne'
  rw [Polynomial.map_mul,Polynomial.map_sub] at hab
  have h1 := congrArg (eval 1) hab
  rw [eval_mul,eval_mul,eval_sub,eval_mul,eval_C,eval_C,group_top hs,group_top hl,hc,
    sub_self,mul_zero,mul_zero] at h1
  have hb := (mul_eq_zero.mp h1.symm).resolve_right hne
  rw [hb,map_zero,zero_mul] at hab
  have e := group_injective (sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp hab).resolve_left (C_ne_zero.mpr ha))).resolve_left (stripped_ne _)))
  rw [e,sub_self,mul_zero,Polynomial.map_zero] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (C_ne_zero.mpr h0)
  have hz' := low_equal hi hj hh (show LowPoly (j+1) 0 from Polynomial.map_zero _)
    (hz.trans (Polynomial.map_zero _).symm)
  exact hne' (by rw [hz',Polynomial.map_zero])


omit [CharZero E] in
theorem apply_strip (hi : Independent π r) (hj : j < r)
    (hs : ∀ z ∈ s, z.order = j) (hl : ∀ z ∈ l, z.order = j)
    (hn : l ≠ 0) (hc : s.card = l.card) (hv : Short (j-1) v)
    (h0 : π x.U ≠ 0) (he : x.L = v.L * groupD s)
    {c : E} (eq : x.D.map π = (v.L.map π + C c) * (groupD l).map π) : False := by
  have hg := congrArg (fun P : E[X] => P.coeff 0) eq
  simp only [D_eq,coeff_map,coeff_add,core_zero,zero_add,map_zero,coeff_C_zero,
    mul_coeff_zero] at hg
  have hn' : c ≠ 0 := left_ne_zero_of_mul (hg ▸ h0 : c * π ((groupD l).coeff 0) ≠ 0)
  apply strip_impossible hi hj hs hl hn hc hv hn'
  rw [D_eq,he,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,hg,map_mul] at eq
  rw [strip0,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_C]
  linear_combination eq

theorem product_nonzero (hi : Independent π r) (hp : 0 < j) (hj : j < r)
    (ht : IsAlgebraic (lower π (j-1)) t) (hs : ∀ z ∈ s, z.order = j) :
    ((s.map D).prod.map π).eval t ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,eval_mul]
    apply mul_ne_zero _ (ih (fun _ hz => hs _ (Multiset.mem_cons_of_mem hz)))
    intro h
    have he := (algebraic_eval ht (partA π j z)).neg
    rw [whole_root (hs z (Multiset.mem_cons_self ..)) (IsRoot.def.mpr h),neg_neg] at he
    exact independent_variable hi hp hj he

theorem no_whole [IsAlgClosed E] (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0) : ¬ HasWhole π j x := by
  intro hh
  obtain ⟨a,ha,hal⟩ := has_constant d h hx ho hn hh
  have hs := short_of_max d.toSizes hx ho le_rfl
  obtain ⟨B,s,hm,hB,h₁,he⟩ := residual d.ind d.lt (x.D_monic.map π)
    (root_lift hs ha hal) (fun _ ht => whole_all d h hx ho hn hh ht)
  have hnc : B ≠ C (B.eval 0) := by
    intro e
    rw [IsRoot.def,he,e,eval_mul,eval_C] at ha
    have h0 := (mul_eq_zero.mp ha).resolve_right (product_nonzero d.ind d.pos d.lt hal h₁)
    exact hm.ne_zero (by rw [e,h0,map_zero])
  obtain ⟨v,s',hv,h₂,hL⟩ := strips hs
  obtain ⟨hc,hF⟩ := compare_split d.ind d.lt d.pos h₂ h₁ hv hL hB hnc he
  have hs' : s ≠ 0 := by
    intro e
    have e' := Multiset.card_eq_zero.mp (hc.trans (by rw [e,Multiset.card_zero]))
    rw [e',Multiset.map_zero,Multiset.prod_zero,mul_one] at hL
    have hvo : x.order = v.order := by rw [← L_degree,← L_degree v,hL]
    obtain ⟨z,hz,hz'⟩ := h.child hx ho
    rw [core_inj hvo hL] at hz
    have := hv z hz
    have := d.pos
    omega
  rw [hF] at he
  exact apply_strip d.ind d.lt h₂ h₁ hs' hc hv hn hL he

end StanleyM3.HFT.Low
