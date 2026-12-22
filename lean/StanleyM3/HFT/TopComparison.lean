module
public import StanleyM3.HFT.NaturalField
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

theorem eval_top (π : R →+* E) (hs : ∀ z ∈ s, z.order = j)
    (a : constants π j) :
    ∃ P : (constants π j)[X], P.Monic ∧ P.natDegree = s.card ∧
      aeval (π (p j)) P = ((s.map D).prod.map π).eval (a : E) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,monic_one,by simp,by simp⟩
  | cons z s ih =>
    have ho := hs _ (Multiset.mem_cons_self ..)
    obtain ⟨P,hP,hd,he⟩ := ih (fun _ hy => hs _ (Multiset.mem_cons_of_mem hy))
    let c : constants π j := ⟨_,mem_algebraicClosure_iff.mpr
      (algebraic_eval (mem_algebraicClosure_iff.mp a.property) (partA π j z))⟩
    have hc : algebraMap (constants π j) E c = aeval (a : E) (partA π j z) := rfl
    refine ⟨(X + C c)*P,(monic_X_add_C _).mul hP,?_,?_⟩
    · rw [natDegree_mul (monic_X_add_C _).ne_zero hP.ne_zero,natDegree_X_add_C,
        hd,Multiset.card_cons,add_comm]
    rw [map_mul,map_add,aeval_X,aeval_C,hc,he,Multiset.map_cons,Multiset.prod_cons,
      Polynomial.map_mul,eval_mul,remove_top ho,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,
      add_comm (π (p j)),← coord_back π (low_A j z),eval_map_algebraMap]
    rfl

omit [CharZero E] in
theorem top_comparison {K : Type} [Field K] [Infinite K] [Algebra K E]
    {u : E} {J B : K[X]} {m n : ℕ} (hu : Transcendental K u)
    (hj : J ≠ 0) (hb : B ≠ C (B.eval 0))
    (eq : ∀ a : K, ∃ P Q Q₀ : K[X], P.Monic ∧ Q.Monic ∧ Q₀.Monic ∧
      P.natDegree = m ∧ Q.natDegree = n ∧ Q₀.natDegree = n ∧
      algebraMap K E (J.eval a) * aeval u P =
        algebraMap K E (B.eval a) * aeval u Q - algebraMap K E (B.eval 0) * aeval u Q₀) :
    m = n ∧ B = J + C (B.eval 0) := by
  have he (a : K) (i : ℕ) (hi : m ≤ i) (hi' : n ≤ i) :
      J.eval a * (if i = m then 1 else 0) =
        (B.eval a - B.eval 0) * (if i = n then 1 else 0) := by
    obtain ⟨P,Q,Q₀,hP,hQ,hQ₀,hd,hq,hq₀,e⟩ := eq a
    have ee : C (J.eval a) * P = C (B.eval a) * Q - C (B.eval 0) * Q₀ :=
      transcendental_iff_injective.mp hu (by rw [map_sub,map_mul,map_mul,map_mul,
        aeval_C,aeval_C,aeval_C,e])
    have coeff {P : K[X]} {b : ℕ} (hm : P.Monic) (hd : P.natDegree = b) (h : b ≤ i) :
        P.coeff i = if i = b then 1 else 0 := by
      split
      · next h' => rw [h',← hd,hm.coeff_natDegree]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have h := congrArg (fun W : K[X] => W.coeff i) ee
    simp only [coeff_sub,coeff_C_mul,coeff hP hd hi,coeff hQ hq hi',coeff hQ₀ hq₀ hi',
      ← sub_mul] at h
    exact h
  rcases lt_trichotomy m n with h|rfl|h
  · exfalso
    apply hb
    apply Polynomial.funext
    intro a
    have hh := he a n h.le le_rfl
    rw [eval_C]
    simpa [h.ne',sub_eq_zero] using hh.symm
  · refine ⟨rfl,Polynomial.funext fun a => ?_⟩
    have hh := he a m le_rfl le_rfl
    simp only [↓reduceIte,mul_one] at hh
    rw [eval_add,eval_C,hh,sub_add_cancel]
  exfalso
  apply hj
  apply Polynomial.funext
  intro a
  simpa [h.ne'] using he a m le_rfl h.le


theorem strips (hs : Short j x) :
    ∃ (v : RTree) (s : Multiset RTree), Short (j-1) v ∧
      (∀ z ∈ s, z.order = j) ∧ x.L = v.L * (s.map D).prod := by
  let l := x.children.filter (fun z => z.order ≠ j)
  let s := x.children.filter (fun z => ¬z.order ≠ j)
  have h : l+s = x.children := Multiset.filter_add_not _ _
  refine ⟨node l,s,?_,?_,?_⟩
  · intro y hy
    rw [children_node] at hy
    obtain ⟨hm,hn⟩ := Multiset.mem_filter.mp hy
    exact Nat.le_sub_one_of_lt ((hs _ hm).lt_of_ne hn)
  · exact fun z hz => not_not.mp (Multiset.mem_filter.mp hz).2
  rw [L_eq,L_eq,children_node,← h,Multiset.map_add,Multiset.prod_add,mul_assoc]

theorem compare_split (hi : Independent π r) (hj : j < r) (hp : 0 < j)
    (hs : ∀ z ∈ s, z.order = j) (hl : ∀ z ∈ l, z.order = j)
    (hv : Short (j-1) v) (he : x.L = v.L * (s.map D).prod)
    {B : E[X]} (hB : B ∈ lifts (algebraMap (constants π j) E))
    (hb : B ≠ C (B.eval 0))
    (eq : x.D.map π = B * (l.map D).prod.map π) :
    s.card = l.card ∧ B = v.L.map π + C (B.eval 0) := by
  let H := constants π j
  let φ := algebraMap H E
  have hj' : v.L.map π ∈ lifts φ := by
    obtain ⟨P,hP⟩ : ∃ P : (lower π (j-1))[X], P.map (algebraMap (lower π (j-1)) E) = v.L.map π :=
      ⟨_,core_coord π hv⟩
    apply (mem_lifts _).mpr
    refine ⟨P.map (algebraMap (lower π (j-1)) H),?_⟩
    rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq,hP]
  obtain ⟨J,hJ⟩ := (mem_lifts _).mp hj'
  obtain ⟨F,hF⟩ := (mem_lifts _).mp hB
  have hjn : J ≠ 0 := by
    intro hz
    rw [hz,Polynomial.map_zero] at hJ
    exact (v.L_monic.map π).ne_zero hJ.symm
  have hfn : F ≠ C (F.eval 0) := by
    intro hz
    apply hb
    rw [← hF]
    conv_lhs => rw [hz,Polynomial.map_C]
    rw [← map_zero (algebraMap H E),eval_map_apply]
  have hu := (independent_variable hi hp hj).extendScalars H
  suffices hh : s.card = l.card ∧ F = J + C (F.eval 0) by
    refine ⟨hh.1,?_⟩
    rw [← hF,← hJ,← map_zero φ,eval_map_apply]
    conv_lhs => rw [hh.2,Polynomial.map_add,Polynomial.map_C]
  apply top_comparison hu hjn hfn
  intro a
  obtain ⟨P,hP,hp',ep⟩ := eval_top π hs a
  obtain ⟨Q,hQ,hq',eq'⟩ := eval_top π hl a
  obtain ⟨Q₀,hQ₀,hq₀,eq₀⟩ := eval_top π hl 0
  refine ⟨P,Q,Q₀,hP,hQ,hQ₀,hp',hq',hq₀,?_⟩
  have hγ := congrArg (eval (0:E)) eq
  rw [D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,← coeff_zero_eq_eval_zero,
    coeff_map,core_zero,map_zero,zero_add,eval_mul] at hγ
  have hh := congrArg (eval (a:E)) eq
  rw [D_eq,he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,eval_add,eval_mul,eval_C,
    eval_mul,hγ,← hJ,← hF] at hh
  rw [ep,eq',eq₀,← eval_map_apply,← eval_map_apply,← eval_map_apply]
  exact eq_sub_of_add_eq hh

end StanleyM3.HFT.Low
