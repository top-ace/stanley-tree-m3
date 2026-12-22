module
public import StanleyM3.HFT.BivariateLift
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

omit [CharZero E] in
theorem width_value {K : Type} [Field K] [Algebra K E] {u : E}
    {P : E[X]} (h : Width K u k P) (hw : Place.Base K w) (hu : 1 < w u) (i : ℕ) :
    w (P.coeff i) ≤ w u^k := by
  obtain ⟨F,hF,e⟩ := h i
  rw [← e]
  by_cases hf : F = 0
  · rw [hf,map_zero,map_zero]; exact zero_le
  rw [hw.large hu hf]
  exact pow_le_pow_right₀ hu.le hF

theorem leading_gap {P : E[X]} (hp : 0 < j)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j)))
    (ht : 1 < w t) (hs : w (π (p j)) < w t^j)
    (h : Width (lower π (j-1)) (π (p j)) k P)
    (he : ∑ i ∈ Finset.Ico 1 (j+1), P.coeff i * (t^i + π (p i)) = 0) :
    w (P.coeff j) < w (π (p j))^k := by
  by_contra! hl
  have heq := (width_value h hw hu j).antisymm hl
  have hj : w (t^j + π (p j)) = w t^j := by rw [w.map_add_eq_of_lt_left (by rwa [map_pow]),map_pow]
  have hpos := pow_pos (zero_lt_one.trans hu) k
  have hz := congrArg w he
  rw [w.map_sum_eq_of_lt (Finset.mem_Ico.mpr ⟨hp,Nat.lt_succ_self j⟩),map_zero,
    map_mul,hj,heq] at hz
  · exact (mul_pos hpos (pow_pos (zero_lt_one.trans ht) j)).ne' hz
  intro i hi
  simp only [Finset.mem_sdiff,Finset.mem_Ico,Finset.mem_singleton] at hi
  rw [map_mul,map_mul,hj,heq]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (width_value h hw hu i) zero_le)
  apply mul_lt_mul_of_pos_left _ hpos
  apply (w.map_add _ _).trans_lt
  rw [map_pow]
  have hi' : w (π (p i)) ≤ 1 := hw ⟨_,Eliminate.lower_p π hi.1.1 (by omega : i ≤ j-1)⟩
  exact max_lt (pow_lt_pow_right₀ ht (by omega)) (hi'.trans_lt (hu.trans hs))

theorem completion_width {P : E[X]} (hk : 0 < k)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j)))
    (h : Width (lower π (j-1)) (π (p j)) k P) (hl : w (P.coeff j) < w (π (p j))^k) :
    ∃ F : (lower π (j-1))[X], F.natDegree ≤ k ∧ aeval (π (p j)) F =
      ∑ i ∈ Finset.Ico 1 (j+1), π (p i) * P.coeff i := by
  let I := Finset.Ico 1 (j+1)
  have hh (i : ℕ) (hi : i ∈ I) : ∃ f : (lower π (j-1))[X],
      f.natDegree ≤ k ∧ aeval (π (p j)) f = π (p i) * P.coeff i := by
    obtain ⟨f,hf,e⟩ := h i
    have := Finset.mem_Ico.mp hi
    by_cases he : i = j
    · subst i
      have hs : f.natDegree < k := by
        by_cases hz : f = 0
        · simpa [hz] using hk
        rw [← e,hw.large hu hz] at hl
        exact (pow_right_strictMono₀ hu).lt_iff_lt.mp hl
      exact ⟨X*f, natDegree_mul_le.trans (by rw [natDegree_X]; omega),by rw [map_mul,aeval_X,e]⟩
    let c : lower π (j-1) := ⟨_,Eliminate.lower_p π this.1 (by omega : i ≤ j-1)⟩
    exact ⟨C c*f,(natDegree_C_mul_le _ _).trans hf,by rw [map_mul,aeval_C,e]; rfl⟩
  choose! f hd hf using hh
  exact ⟨∑ i ∈ I, f i,natDegree_sum_le_of_forall_le _ _ hd,by
    rw [map_sum]; exact Finset.sum_congr rfl hf⟩


variable [IsAlgClosed E]

theorem cross_width (d : Data π r j l m) (h : Separated r j k l m)
    (hn : ∀ x : RTree, x.order = r → π x.U ≠ 0)
    (hx : x ∈ l+m) (hy : y ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (ht' : (y.D.map π).IsRoot t) :
    Width (lower π (j-1)) (π (p j)) k (x.D.map π - y.D.map π) := by
  obtain ⟨W,hw,hu⟩ := infinity (independent_variable d.ind d.pos d.lt)
  have ⟨ho,hk⟩ := (scale d h hn).1 x hx
  have ⟨ho',hk'⟩ := (scale d h hn).1 y hy
  obtain ⟨hl,hs⟩ := root_large d h hx ho (hn x ho) hw hu ht
  let P := x.L.map π - y.L.map π
  have hP : Width (lower π (j-1)) (π (p j)) k P :=
    (width_core π (short_of_max d.toSizes hx ho le_rfl) hk).sub
      (width_core π (short_of_max d.toSizes hy ho' le_rfl) hk')
  have h0 : P.coeff 0 = 0 := by simp [P,core_zero]
  have hd : P.natDegree ≤ j := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
    unfold P
    rw [coeff_sub,coeff_map,coeff_map,common d y hy ho' x hx ho b hb,sub_self]
  have he := difference_relation ho ho' d.lt.le ht ht' (P := P) rfl h0 hd
  have hg := leading_gap d.pos hw hu hl hs hP he
  obtain ⟨F,hF,eF⟩ := completion_width h.pos hw hu hP hg
  have hh : π x.U - π y.U = ∑ i ∈ Finset.Ico 1 (j+1), π (p i) * P.coeff i := by
    have he' : Eliminate.L r (π ∘ p) (x.D.map π-y.D.map π) = 0 := by
      rw [Eliminate.L_sub,Eliminate.L_tree π ho.le,Eliminate.L_tree π ho'.le,sub_self]
    have e : x.D.map π-y.D.map π = P + C (π x.U - π y.U) := by
      unfold P
      rw [D_eq,D_eq,Polynomial.map_add,Polynomial.map_add,Polynomial.map_C,Polynomial.map_C,map_sub]
      ring
    rw [e,Eliminate.L_add,Eliminate.L_C,Eliminate.L_cut (hd.trans d.lt.le),
      ← Eliminate.L_cut hd,Eliminate.L,h0,sub_zero,add_neg_eq_zero] at he'
    exact he'.symm
  intro i
  by_cases hi : i = 0
  · refine ⟨F,hF,?_⟩
    simp only [hi,coeff_sub,coeff_map,D_eq,coeff_add,core_zero,zero_add,coeff_C_zero,hh,eF]
  obtain ⟨f,hf,ef⟩ := hP i
  exact ⟨f,hf,by rw [ef]; simp [P,D_eq,coeff_C,hi]⟩

end StanleyM3.HFT.Low
