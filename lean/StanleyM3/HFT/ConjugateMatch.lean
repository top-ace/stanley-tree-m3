module
public import StanleyM3.HFT.Partners
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

section
omit [CharZero E]
variable {K : Type} [Field K] [Algebra K E] (H : IntermediateField K E)

def specialize (b : E) : H[X] →+* E := (aeval b).toRingHom
def extend (P : K[X]) : H[X][X] := (P.map (algebraMap K H)).map C

theorem specialize_C (b : E) (a : H) : specialize H b (C a) = a.val := aeval_C _ _
theorem specialize_X (b : E) : specialize H b X = b := aeval_X _

theorem specialize_extend (b : E) (P : K[X]) :
    (extend H P).map (specialize H b) = P.map (algebraMap K E) := by
  have e : (specialize H b).comp C = algebraMap H E := RingHom.ext (aeval_C b)
  rw [extend,Polynomial.map_map,e,Polynomial.map_map,← IsScalarTower.algebraMap_eq]

/-- A monic divisibility survives every conjugate substitution. This
uses the remainder over H[U] before adjoining any root. -/
theorem transfer {P : K[X]} (hm : P.Monic) (hp : 0 < P.natDegree) {w u b : E}
    (hw : w ∈ H) (hb : ∀ f : H[X], aeval u f = 0 → aeval b f = 0)
    (Y : H[X][X]) (hd : P.map (algebraMap K E) + C w ∣ Y.map (specialize H u)) :
    P.map (algebraMap K E) + C w ∣ Y.map (specialize H b) := by
  let D := extend H P + C (C (⟨w,hw⟩ : H))
  have hh : D.Monic := by
    apply ((hm.map (algebraMap K H)).map C).add_of_left
    apply degree_lt_degree
    rw [natDegree_C,(hm.map _).natDegree_map,hm.natDegree_map]
    exact hp
  have e (c : E) : D.map (specialize H c) = P.map (algebraMap K E) + C w := by
    unfold D
    rw [Polynomial.map_add,specialize_extend,Polynomial.map_C,specialize_C]
  rw [← e u,← modByMonic_eq_zero_iff_dvd (hh.map _),← map_modByMonic _ hh] at hd
  rw [← e b,← modByMonic_eq_zero_iff_dvd (hh.map _),← map_modByMonic _ hh]
  ext i
  have he := congrArg (fun Q : E[X] => Q.coeff i) hd
  rw [coeff_map,coeff_zero] at he
  rw [coeff_map,coeff_zero]
  exact hb _ he

end

variable (H : IntermediateField (lower π (j-1)) E)

def matchPoly (N Q : R[X]) : H[X][X] :=
  C X * extend H (Q.map (coord π (j-1))) - extend H (N.map (coord π (j-1)))

theorem coord_back (π : R →+* E) (h : LowPoly j N) :
    (N.map (coord π (j-1))).map (algebraMap (lower π (j-1)) E) = N.map π := by
  ext i
  rw [coeff_map,coeff_map,coeff_map,coord_apply,h.coeff]

theorem candidate_low (hc : Candidate j N Q) : LowPoly j N ∧ LowPoly j Q := by
  rcases hc with ⟨h,_,rfl⟩|h
  · exact ⟨h,Polynomial.map_zero _⟩
  · exact ⟨h.num,h.den⟩

theorem match_at (b : E) (hc : Candidate j N Q) :
    (matchPoly H N Q).map (specialize H b) = C b * Q.map π - N.map π := by
  rw [matchPoly,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,specialize_X,
    specialize_extend,specialize_extend,coord_back π (candidate_low hc).1,
    coord_back π (candidate_low hc).2]

theorem realizes_match (hi : Independent π r) (hj : j < r)
    (ht : Transcendental (lower π (j-1)) t) (hc : Candidate j N Q) (b : E)
    (he : ((matchPoly H N Q).map (specialize H b)).eval t = 0) : Realizes π j t b := by
  rw [match_at H b hc,eval_sub,eval_mul,eval_C,sub_eq_zero,
    ← coord_back π (candidate_low hc).1,← coord_back π (candidate_low hc).2,
    eval_map,eval_map,← aeval_def,← aeval_def] at he
  rcases hc with ⟨hl,hn,rfl⟩|hr
  · exfalso
    apply value_ne hi hj ht hl hn
    simpa [value] using he.symm
  · exact ⟨_,_,hr,he.symm⟩


theorem assemble (hi : Independent π r) (hj : j < r)
    (ht : Transcendental (lower π (j-1)) t)
    (s : Multiset R[X]) (hs : ∀ f ∈ s, ∃ N Q, Candidate j N Q ∧ f = C (p j)*Q-N) :
    ∃ Y : H[X][X], Y.map (specialize H (π (p j))) = s.prod.map π ∧
      ∀ b : E, ((Y.map (specialize H b)).eval t = 0) → Realizes π j t b := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @cons f s ih =>
    obtain ⟨N,Q,hc,rfl⟩ := hs f (by simp)
    obtain ⟨Y,hy,hr⟩ := ih (fun f hf => hs f (Multiset.mem_cons_of_mem hf))
    refine ⟨matchPoly H N Q * Y,?_,?_⟩
    · rw [Polynomial.map_mul,match_at H _ hc,hy,Multiset.prod_cons,Polynomial.map_mul,
        Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C]
    · intro b he
      rw [Polynomial.map_mul,eval_mul] at he
      rcases mul_eq_zero.mp he with h|h
      · exact realizes_match H hi hj ht hc b h
      · exact hr b h

theorem trace_product [IsAlgClosed E] (hi : Independent π r) (hj : j < r) (hj0 : 0 < j)
    {F : Polynomial (lower π (j-1))} (hm : F.Monic) (hf : F.natDegree = r)
    (s : Multiset R[X]) (hs : ∀ f ∈ s, ∃ N Q, Candidate j N Q ∧ f = C (p j)*Q-N)
    {w : E} (hd : F.map (algebraMap (lower π (j-1)) E) + C w ∣ s.prod.map π) :
    IsAlgebraic (lower π (j-1)) w := by
  by_contra hw
  let K := lower π (j-1)
  have he : (F.map (algebraMap K E) + C w).degree ≠ 0 := by
    intro h0
    have h1 : (F.map (algebraMap K E) + C w).natDegree = 0 := by rw [natDegree,h0]; rfl
    rw [natDegree_add_C,hm.natDegree_map,hf] at h1
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ he
  rw [IsRoot.def,eval_add,eval_map,eval_C,← aeval_def] at ht
  have ew : w = -aeval t F := eq_neg_of_add_eq_zero_right ht
  have htr : Transcendental K t := fun h0 => hw (ew.symm ▸ (algebraic_eval h0 F).neg)
  let L := K⟮aeval t F⟯
  obtain ⟨Y,hy,hr⟩ := assemble L hi hj htr s hs
  rw [← hy] at hd
  apply trace_match hi hj hj0 htr hf (π (p j))
  intro b hb
  have hwL : w ∈ L := ew.symm ▸ L.neg_mem (mem_adjoin_simple_self K _)
  obtain ⟨g,hg⟩ := transfer L hm (by omega) hwL hb Y hd
  apply hr b
  rw [hg,eval_mul,eval_add,eval_map,eval_C,← aeval_def,ht,zero_mul]

end StanleyM3.HFT.High
