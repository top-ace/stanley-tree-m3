module
public import StanleyM3.HFT.ChildCount
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

theorem absent_candidate (hs : Short j x) (hm : Missing j x) (hx : x.order = r)
    (hy : y.order = r) (hsy : Short j y) (hmy : Missing j y) (hne : y ≠ x)
    (hj : j < r) (hj0 : 0 < j)
    (ht : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    ∃ N Q, Candidate j N Q ∧ difference r x y = C (p j)*Q-N := by
  have hq {w : RTree} (ha : Short j w) (hb : Missing j w) :
      LowPoly j (C (theta j w)) := by
    unfold LowPoly theta
    rw [Polynomial.map_C]
    exact congrArg C (cut_coeff (short_missing ha hb) _)
  have hc {w : RTree} (ha : Short j w) (hb : Missing j w) :
      (A j w).coeff j = theta j w := by
    rw [A,coeff_map,D_eq,coeff_add,coeff_C,ite_eq_right hj0.ne',add_zero]
    exact cut_coeff (short_missing ha hb) _
  have ex := missing_form hs (hj.trans_eq hx.symm) hj0 hm
  have ey := missing_form hsy (hj.trans_eq hy.symm) hj0 hmy
  rw [hx] at ex
  rw [hy,translated_same hx hy ht] at ey
  refine ⟨A j x - A j y,C (theta j y) - C (theta j x),?_,?_⟩
  · apply constant_den ((low_A _ _).sub (low_A _ _))
      ((hq hsy hmy).sub (hq hs hm)) (num_le ht)
    · rw [← map_sub,natDegree_C]
    · rw [coeff_sub,hc hs hm,hc hsy hmy,← map_sub,leadingCoeff_C,neg_sub]
    · intro he hn
      have hD : y.D = x.D := by rw [ey,ex,sub_eq_zero.mp hn,sub_eq_zero.mp he]
      exact hne (barred_injective (congrArg (Polynomial.map barR) hD))
  rw [difference,ite_eq_left hy,ex,ey]
  ring

variable [IsAlgClosed E]

theorem absent_left (d : Data π r j l m) (hx : x ∈ l) (ho : x.order = r)
    (hall : ∀ y ∈ l+m, y.order = r → Missing j y) :
    IsAlgebraic (lower π (j-1)) (π x.U) := by
  have hs : x ∈ l+m := Multiset.mem_add.mpr (.inl hx)
  have hxs := short_of_max d.toSizes hs ho le_rfl
  apply trace_product d.ind d.lt d.pos (x.L_monic.map (coord π (j-1)))
    (by rw [x.L_monic.natDegree_map,L_degree,ho]) (m.map (difference r x))
  · intro f hf
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hf
    have h : y ∈ l+m := Multiset.mem_add.mpr (.inr hy)
    rcases d.split y h with ⟨he,hsy⟩|he
    · exact absent_candidate hxs (hall x hs ho) ho he hsy (hall _ h he)
        (fun e => Multiset.disjoint_left.mp d.disj hx (e ▸ hy)) d.lt d.pos (common d x hs ho y h he)
    have := d.lt
    rw [difference,ite_eq_right (by omega : y.order ≠ r)]
    exact smaller_pair he
  rw [core_coord π (short_missing hxs (hall x hs ho)),← Polynomial.map_C,← Polynomial.map_add,← D_eq]
  apply difference_dvd
  rw [← d.eq]
  obtain ⟨s',e⟩ := Multiset.exists_cons_of_mem hx
  rw [e,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul]
  exact dvd_mul_right _ _

theorem some_present (d : Data π r j l m) (ha : Attained r j l m) :
    ∃ x ∈ l+m, x.order = r ∧ ∃ z ∈ x.children, z.order = j := by
  by_contra! hall
  obtain ⟨z,hz,ho|⟨ho,w,hw,he⟩⟩ := ha
  case inr => exact hall z hz ho w hw he
  obtain ⟨t,ht⟩ := root_exists π z
  obtain ⟨x,hx,hne,ht'⟩ := root_partner d hz ht
  rcases d.split x hx with ⟨ho',hs⟩|he
  case inr => exact hne (smaller_unique d.ind d.lt ho.le he ht ht')
  have hal : IsAlgebraic (lower π (j-1)) (π x.U) := by
    rcases Multiset.mem_add.mp hx with h|h
    · exact absent_left d h ho' hall
    exact absent_left (data_swap d) h ho' (by rw [add_comm]; exact hall)
  have htr : Transcendental (lower π (j-1)) t := by
    intro h
    have e := (algebraic_eval h (partA π j z)).neg
    rw [whole_root ho ht,neg_neg] at e
    exact independent_variable d.ind d.pos d.lt e
  rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,
    ← core_coord π (short_missing hs (hall _ hx ho')),eval_map,← aeval_def] at ht'
  have hl := (x.L.map (coord π (j-1))).transcendental
    (by rw [x.L_monic.natDegree_map,L_degree]; exact x.order_pos.ne')
    (by rw [(x.L_monic.map _).leadingCoeff]; exact one_mem _)
  exact htr.aeval_of_transcendental hl (by rw [eq_neg_of_add_eq_zero_left ht']; exact hal.neg)

end StanleyM3.HFT.Low
