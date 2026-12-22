module
public import StanleyM3.HFT.WholeMatch
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

abbrev constants (π : R →+* E) (j : ℕ) := algebraicClosure (lower π (j-1)) E
abbrev rational (π : R →+* E) (j : ℕ) := (constants π j)⟮π (p j)⟯

theorem rat_mem {a : E} (ha : a ∈ lower π j) : a ∈ rational π j := by
  have h : (lower π (j-1))⟮π (p j)⟯ ≤ (rational π j).restrictScalars (lower π (j-1)) :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self (constants π j) (π (p j)))
  exact h (low_adjoin π j ha)

theorem const_mem {a : E} (ha : IsAlgebraic (lower π (j-1)) a) : a ∈ rational π j :=
  (rational π j).algebraMap_mem (⟨a,mem_algebraicClosure_iff.mpr ha⟩ : constants π j)

theorem rat_low (π : R →+* E) {P : R[X]} (h : LowPoly (j+1) P) :
    P.map π ∈ lifts (algebraMap (rational π j) E) := by
  apply (lifts_iff_coeff_lifts _).mpr
  intro i
  rw [coeff_map]
  have he : cut j (P.coeff i) = P.coeff i := h.coeff i
  exact ⟨⟨_,rat_mem (he ▸ low_mem π j (P.coeff i))⟩,rfl⟩

theorem root_lift (hs : Short j x) (ht : (x.D.map π).IsRoot t)
    (ha : IsAlgebraic (lower π (j-1)) t) :
    x.D.map π ∈ lifts (algebraMap (rational π j) E) := by
  have hl := rat_low π (low_core hs)
  obtain ⟨P,he⟩ := (mem_lifts _).mp hl
  have hc : π x.U ∈ rational π j := by
    let a : rational π j := ⟨_,const_mem ha⟩
    rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,← he] at ht
    rw [eq_neg_of_add_eq_zero_right ht]
    apply neg_mem
    change (P.map (algebraMap (rational π j) E)).eval (algebraMap (rational π j) E a) ∈ _
    rw [eval_map_apply]
    exact (P.eval a).property
  rw [D_eq,Polynomial.map_add,Polynomial.map_C]
  exact add_mem hl (C'_mem_lifts ⟨⟨_,hc⟩,rfl⟩)

theorem whole_dvd (hi : Independent π r) (hj : j < r) (hz : z.order = j)
    (he : (z.D.map π).IsRoot t) {P : E[X]}
    (hl : P ∈ lifts (algebraMap (rational π j) E)) (hp : P.IsRoot t) :
    ∃ Q, Q ∈ lifts (algebraMap (rational π j) E) ∧ P = z.D.map π * Q := by
  let H := constants π j
  let F := rational π j
  let φ := algebraMap F E
  obtain ⟨Z,hZ⟩ := (mem_lifts _).mp (rat_low π (low_whole hz))
  obtain ⟨P₀,hP⟩ := (mem_lifts _).mp hl
  have hm : Z.Monic := monic_of_injective φ.injective (by rw [hZ]; exact z.D_monic.map _)
  have hd : Z.natDegree = j := by
    rw [← hm.natDegree_map φ,hZ,z.D_monic.natDegree_map,D_degree,hz]
  have htr := (independent_variable hi (show 1 ≤ j from hz ▸ z.order_pos) hj).extendScalars H
  obtain ⟨W,hw,hu⟩ := infinity htr
  have hbase : Place.Base (lower π (j-1)) W.valuation :=
    fun c => hw (algebraMap (lower π (j-1)) H c)
  obtain ⟨ht,hu'⟩ := whole_size hbase hz he hu
  have h₀ : aeval t Z = 0 := by rw [← eval_map_algebraMap,hZ]; exact he
  have hir := forced_irred hw hu ht hu' (fun a : F => a.property) hm.ne_zero h₀ hd.le
  have hdv : Z ∣ P₀ := by
    by_contra h
    have hc := (hir.coprime_iff_not_dvd.mpr h).map (aeval (R := F) t).toRingHom
    change IsCoprime (aeval t Z) (aeval t P₀) at hc
    have h₁ : aeval t P₀ = 0 := by rw [← eval_map_algebraMap,hP]; exact hp
    rw [h₀,h₁] at hc
    exact (hc.isUnit_of_dvd (dvd_refl _)).ne_zero rfl
  obtain ⟨q,hq⟩ := hdv
  exact ⟨q.map φ,(mem_lifts _).mpr ⟨q,rfl⟩,by rw [← hP,hq,Polynomial.map_mul,hZ]⟩


theorem residual [IsAlgClosed E] (hi : Independent π r) (hj : j < r)
    {P : E[X]} (hm : P.Monic) (hl : P ∈ lifts (algebraMap (rational π j) E))
    (h : ∀ a, P.IsRoot a → Transcendental (lower π (j-1)) a → Whole π j a) :
    ∃ (B : E[X]) (s : Multiset RTree), B.Monic ∧ B ∈ lifts (algebraMap (constants π j) E) ∧
      (∀ y ∈ s, y.order = j) ∧ P = B * (s.map D).prod.map π := by
  classical
  induction P using WellFounded.induction (measure (fun P : E[X] => P.natDegree)).wf with
  | h P ih =>
    by_cases hb : ∀ a ∈ P.roots, IsAlgebraic (lower π (j-1)) a
    · refine ⟨P,0,hm,?_,by simp,by simp⟩
      rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hm]
      apply multiset_prod_mem
      intro Q hQ
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hQ
      let b : constants π j := ⟨_,mem_algebraicClosure_iff.mpr (hb a ha)⟩
      exact (mem_lifts _).mpr ⟨X-C b,by rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]; rfl⟩
    push Not at hb
    obtain ⟨a,ha,htr⟩ := hb
    have ht := (mem_roots hm.ne_zero).mp ha
    obtain ⟨z,hz,he⟩ := h a ht htr
    obtain ⟨Q,hq,e⟩ := whole_dvd hi hj hz he hl ht
    have hm' := (z.D_monic.map π).of_mul_monic_left (e ▸ hm : (z.D.map π * Q).Monic)
    have hd : Q.natDegree < P.natDegree := by
      rw [e,natDegree_mul (z.D_monic.map π).ne_zero hm'.ne_zero,z.D_monic.natDegree_map,D_degree]
      exact Nat.lt_add_of_pos_left z.order_pos
    obtain ⟨B,s,hmB,hB,hs,eq⟩ := ih Q hd hm' hq (fun t ht => h t (by
      rw [e,IsRoot.def,eval_mul,IsRoot.def.mp ht,mul_zero]))
    refine ⟨B,z ::ₘ s,hmB,hB,?_,?_⟩
    · simpa [hz] using hs
    rw [e,eq,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,mul_left_comm]

end StanleyM3.HFT.Low
