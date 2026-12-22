module
public import StanleyM3.HFT.ValueGap
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
open IntermediateField Place Branch
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {K : Type} [Field K] [Algebra K E] {u a b : E}

omit [CharZero E] in
theorem middle_sum {c f : ℕ → E} (hw : Place.Base K w)
    (hu : 1 < w u) (ht : 1 < w t) (h : w t^j < w u)
    (hf : ∀ i, 1 ≤ i → i < j → w (f i) ≤ 1) (he : f j = u)
    (hc : ∀ i, c i ∈ K⟮u⟯) (hn : ∃ i ∈ Finset.Ico 1 (j+1), c i ≠ 0) :
    ∑ i ∈ Finset.Ico 1 (j+1), c i*(t^i+f i) ≠ 0 := by
  let I := Finset.Ico 1 (j+1)
  have hlow (i : ℕ) (hi : i ∈ I) (hb : i < j) : w (t^i+f i) = w t^i := by
    have h1 := (Finset.mem_Ico.mp hi).1
    rw [w.map_add_eq_of_lt_left (by
      rw [map_pow]; exact (hf i h1 hb).trans_lt (one_lt_pow₀ ht (by omega))),map_pow]
  have htop : w (t^j+f j) = w u := by
    rw [he,w.map_add_eq_of_lt_right (by rwa [map_pow])]
  have hboth (i : ℕ) (hi : i ∈ I) : 1 < w (t^i+f i) ∧ w (t^i+f i) ≤ w u := by
    have := Finset.mem_Ico.mp hi
    by_cases hi' : i = j
    · rw [hi',htop]; exact ⟨hu,le_rfl⟩
    rw [hlow i hi (by omega)]
    exact ⟨one_lt_pow₀ ht (by omega), (pow_le_pow_right₀ ht.le (by omega : i ≤ j)).trans h.le⟩
  refine single_term hw hu (fun i _ => hc i) hn
    (fun i hi => zero_lt_one.trans (hboth i hi).1) ?_ ?_
  · intro i hi b hb hib
    have := Finset.mem_Ico.mp hb
    rw [hlow i hi (by omega)]
    by_cases e : b = j
    · rw [e,htop]; exact (pow_lt_pow_right₀ ht (by omega : i < j)).trans h
    rw [hlow b hb (by omega)]
    exact pow_lt_pow_right₀ ht hib
  intro i hi b hb
  exact (hboth i hi).2.trans_lt (lt_mul_of_one_lt_right (zero_lt_one.trans hu) (hboth b hb).1)

variable [IsAlgClosed E]

theorem shared_large (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0)
    (hy : y ∈ l+m) (ho' : y.order = r) (hne : x ≠ y)
    (h₀ : (x.D.map π).IsRoot t) (h₁ : (y.D.map π).IsRoot t)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j))) (ht : 1 < w t) :
    w (π (p j)) < w t^j := by
  have sx := short_of_max d.toSizes hx ho le_rfl
  have sy := short_of_max d.toSizes hy ho' le_rfl
  have ha := common d x hx ho y hy ho'
  have hl := low_delta sx sy ho ho' d.lt ha
  rcases lt_trichotomy (w t^j) (w (π (p j))) with hlt|he|hgt
  · let P := x.L.map π - y.L.map π
    have h0 : P.coeff 0 = 0 := by simp [P,core_zero]
    have hne' : P ≠ 0 := fun hz => hne (core_inj (ho.trans ho'.symm)
      (low_equal d.ind d.lt (low_core sx) (low_core sy) (sub_eq_zero.mp hz)))
    have hd : P.natDegree ≤ j := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
      unfold P
      rw [coeff_sub,coeff_map,coeff_map,ha b hb,sub_self]
    have hp : 1 ≤ P.natDegree := by
      by_contra! hz
      exact hne' (by rw [eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0),h0,map_zero])
    have hc (i : ℕ) : P.coeff i ∈ (lower π (j-1))⟮π (p j)⟯ := by
      apply low_adjoin
      unfold P
      rw [coeff_sub,coeff_map,coeff_map]
      apply sub_mem
      · exact (cut_coeff sx i) ▸ low_mem π j (x.L.coeff i)
      · exact (cut_coeff sy i) ▸ low_mem π j (y.L.coeff i)
    exfalso
    apply middle_sum (f := π ∘ p) hw hu ht hlt ?_ rfl hc
      ⟨P.natDegree,Finset.mem_Ico.mpr ⟨hp,Nat.lt_succ_of_le hd⟩,leadingCoeff_ne_zero.mpr hne'⟩
      (difference_relation ho ho' d.lt.le h₀ h₁ rfl h0 hd)
    exact fun i hi hi' => hw ⟨_,Eliminate.lower_p π hi (by omega : i ≤ j-1)⟩
  · exfalso
    refine irrdiff d h hx ho hn hy ho' hne ?_ h₀ h₁
    have e := coord_back π hl
    change ((y.D-x.D).map (coord π j)).map (algebraMap (lower π j) E) = _ at e
    apply forced_irred hw hu ht he (fun a : lower π j => low_adjoin π j a.property)
    · intro hz
      rw [hz,Polynomial.map_zero] at e
      apply (diagonal_delta hne (ho.trans ho'.symm) hl).1
      rw [low_equal d.ind d.lt hl (show LowPoly (j+1) 0 from Polynomial.map_zero _)
        (e.symm.trans (Polynomial.map_zero _).symm),Polynomial.map_zero,Polynomial.map_zero]
    · rw [aeval_def,← eval_map,e,Polynomial.map_sub,eval_sub,
        IsRoot.def.mp h₀,IsRoot.def.mp h₁,sub_self]
    rw [Polynomial.map_sub]
    exact diff_degree _ ha
  exact hgt


theorem natural_partner (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0)
    (h₀ : (x.D.map π).IsRoot t)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j))) (ht : 1 < w t)
    (hbound : w t^j ≤ w (π (p j))) :
    ∃ z ∈ l+m, z.order = j ∧ (z.D.map π).IsRoot t := by
  obtain ⟨y,hy,hne,h₁⟩ := root_partner d hx h₀
  rcases d.split y hy with ⟨he,_⟩|he
  · exact ((shared_large d h hx ho hn hy he hne h₀ h₁ hw hu ht).not_ge hbound).elim
  have htr : Transcendental (lower π (j-1)) t := fun ha => ht.not_ge (trivial_alg hw ha)
  exact ⟨y,hy,(small_match d.lt he htr h₁).1,h₁⟩

end StanleyM3.HFT.Low
