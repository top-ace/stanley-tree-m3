module
public import StanleyM3.HFT.ForceEquality

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

/-- At least one distinct root for every conjugate of the first direction.
The count here is a finset cardinality, even if the roof has multiple roots. -/
theorem distinct_lifts [CharZero K] [IsAlgClosed E] (hP : Reverse K t u P)
    (hb : Box p (p*P.natDegree) P) (hw : Place.Base K w) (ht : 1 < w t)
    (ha : IsAlgebraic K a) (hu : w (u-a*t^p) < w t^p) :
    ∃ s : Finset E, s.card = (minpoly K a).natDegree ∧
      ∃ f : E → E, Set.InjOn f ↑s ∧ ∀ b ∈ s, aeval b (minpoly K a) = 0 ∧
        (P.map (along K t)).IsRoot (f b) ∧ w (f b-b*t^p) < w t^p := by
  classical
  let s := ((minpoly K a).aroots E).toFinset
  have mem {b : E} (h : b ∈ s) := mem_aroots.mp (Multiset.mem_toFinset.mp h)
  have alg {b : E} (h : b ∈ s) : IsAlgebraic K b := ⟨_,mem h⟩
  refine ⟨s,?_,?_⟩
  · have hn : ((minpoly K a).aroots E).Nodup :=
      nodup_roots (minpoly.irreducible ha.isIntegral).separable.map
    rw [Multiset.toFinset_card_of_nodup hn,aroots_def,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]
  have lift (b : E) (h : b ∈ s) :
      ∃ z, (P.map (along K t)).IsRoot z ∧ w (z-b*t^p) < w t^p := by
    have he := aeval_eq_zero_of_dvd_aeval_eq_zero (hP.leading hb hw ht ha hu) (mem h).2
    have hl := hb.approx hw ht (trivial_alg hw (alg h)) (u:=b*t^p)
      (by rw [sub_self,map_zero]; exact pow_pos (zero_lt_one.trans ht) _)
    rw [he,zero_mul,sub_zero,val₂,pow_mul,← hP.monic.natDegree_map (along K t)] at hl
    obtain ⟨z,hz,hnear⟩ := near_root (hP.monic.map _) hl
    exact ⟨z,hz,by rwa [w.map_sub_swap]⟩
  choose! f hf hn using lift
  refine ⟨f,?_,fun b h => ⟨(mem h).2,hf b h,hn b h⟩⟩
  intro b hb' c hc e
  by_contra hne
  have h := hn b hb'
  rw [e,w.map_sub_swap] at h
  have h' := near_chain h (hn c hc)
  rw [← sub_mul,map_mul,map_pow,unit_alg hw ((alg hb').sub (alg hc))
    (sub_ne_zero.mpr hne),one_mul] at h'
  exact lt_irrefl _ h'

/-- The distance threshold forces coincidence and hence at least d
different matched pairs, with one pair above each conjugate direction. -/
theorem matched_multiplicity [CharZero K] [IsAlgClosed E] [CharZero E] (hP : Reverse K t u P) (hQ : Reverse K y u Q)
    (hd : P.natDegree ≤ n) (hd' : Q.natDegree ≤ n) (hn : d ≤ n) (hn' : n ≤ d+1) (hdd : 1 < d)
    (hb : Box p (p*P.natDegree) P) (hr : Box p (p*Q.natDegree) Q)
    (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a) (ha' : a ≠ 0)
    (hu : w (u-a*t^p) < w t^p) (heq : (minpoly K a).natDegree = d)
    (hp : 0 < p) (hy : w (y-t) < w t)
    {L : Γ} {B : ℕ} (hL : L*w t = w t^r*w (y-t))
    (hB : L ≤ w t^B) (hg : B+p*n+slack p d n < r) :
    y = t ∧ P = Q ∧ P.resultant Q P.natDegree Q.natDegree = 0 ∧
    ∃ s : Finset E, s.card = d ∧ ∃ f : E → E, Set.InjOn f ↑s ∧ ∀ b ∈ s,
      aeval b (minpoly K a) = 0 ∧ (P.map (along K t)).IsRoot (f b) ∧
        (Q.map (along K y)).IsRoot (f b) ∧ w (f b-b*t^p) < w t^p := by
  have e := force_equal hP hQ hd hd' hn hn' hdd hb hr hw ht ha ha' hu heq hp hy hL hB hg
  subst y
  have hPQ := Polynomial.map_injective (along K t) (transcendental_iff_injective.mp hP.tr)
    (hP.eqn.trans hQ.eqn.symm)
  subst Q
  obtain ⟨s,hs,f,hf,h⟩ := distinct_lifts hP hb hw ht ha hu
  refine ⟨rfl,rfl,Polynomial.resultant_self_eq_zero _ ?_,s,hs.trans heq,f,hf,fun b h' =>
    ⟨(h b h').1,(h b h').2.1,(h b h').2⟩⟩
  rw [hP.degree]
  exact (minpoly.natDegree_pos hP.alg.isIntegral).ne'

end StanleyM3.HFT.Low
