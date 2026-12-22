module
public import StanleyM3.HFT.IrrDiff
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
open IntermediateField Place Branch
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {K : Type} [Field K] [Algebra K E] {u a b : E}

theorem low_adjoin (π : R →+* E) (j : ℕ) {a : E} (ha : a ∈ lower π j) :
    a ∈ (lower π (j-1))⟮π (p j)⟯ := by
  let F := (lower π (j-1))⟮π (p j)⟯
  have h : lower π j ≤ F.restrictScalars ℚ := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
    rcases hj.eq_or_lt with h|h
    · subst i
      exact mem_adjoin_simple_self _ _
    exact F.algebraMap_mem ⟨_,Eliminate.lower_p π hi (by omega : i ≤ j-1)⟩
  exact h ha

omit [CharZero E] in
theorem value_gap (hw : Place.Base K w) (hu : 1 < w u)
    (ha : a ∈ K⟮u⟯) (hb : b ∈ K⟮u⟯) (h : w a < w b) : w a * w u ≤ w b := by
  by_cases h0 : w a = 0
  · rw [h0,zero_mul]; exact zero_le
  have hb' : 0 < w b := zero_le.trans_lt h
  have he : a / b ∈ K⟮u⟯ := div_mem ha hb
  obtain ⟨P,Q,hp⟩ := (mem_adjoin_simple_iff _ _).mp he
  have eh := congrArg w hp
  rw [map_div₀,map_div₀] at eh
  have hn : w a / w b ≠ 0 := div_ne_zero h0 hb'.ne'
  have hP : P ≠ 0 := fun e => hn (by rw [eh,e,map_zero,map_zero,zero_div])
  have hQ : Q ≠ 0 := fun e => hn (by rw [eh,e,map_zero,map_zero,div_zero])
  rw [hw.large hu hP,hw.large hu hQ] at eh
  have hl : w u^P.natDegree < w u^Q.natDegree :=
    (div_lt_one₀ (pow_pos (zero_lt_one.trans hu) _)).mp
      (eh ▸ (div_lt_one₀ hb').mpr h)
  have hd := (pow_right_strictMono₀ hu).lt_iff_lt.mp hl
  rw [← div_le_one₀ hb',mul_div_right_comm,eh,div_mul_eq_mul_div,
    div_le_one₀ (pow_pos (zero_lt_one.trans hu) _),← pow_succ]
  exact pow_le_pow_right₀ hu.le hd

omit [CharZero E] in
theorem single_term (hw : Place.Base K w) (hu : 1 < w u)
    {I : Finset ℕ} {c g : ℕ → E} (hc : ∀ i ∈ I, c i ∈ K⟮u⟯)
    (hn : ∃ i ∈ I, c i ≠ 0)
    (hg : ∀ i ∈ I, 0 < w (g i))
    (hinc : ∀ i ∈ I, ∀ b ∈ I, i < b → w (g i) < w (g b))
    (hgap : ∀ i ∈ I, ∀ b ∈ I, w (g i) < w u * w (g b)) :
    ∑ i ∈ I, c i * g i ≠ 0 := by
  obtain ⟨a,ha,hne⟩ := hn
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image I (fun i => w (c i)) ⟨a,ha⟩
  let S := I.filter (fun i => w (c i) = w (c d))
  obtain ⟨b,hb,hbig⟩ := Finset.exists_max_image S id ⟨d,Finset.mem_filter.mpr ⟨hd,rfl⟩⟩
  obtain ⟨hb',hbe⟩ := Finset.mem_filter.mp hb
  have hb0 : 0 < w (c b) := (w.pos_iff.mpr hne).trans_le ((hmax a ha).trans_eq hbe.symm)
  apply w.pos_iff.mp
  rw [w.map_sum_eq_of_lt hb']
  · rw [map_mul]; exact mul_pos hb0 (hg b hb')
  intro i hi
  simp only [Finset.mem_sdiff,Finset.mem_singleton] at hi
  rw [map_mul,map_mul]
  rcases ((hmax i hi.1).trans_eq hbe.symm).eq_or_lt with e|e
  · have hil : i ≤ b := hbig i (Finset.mem_filter.mpr ⟨hi.1, e.trans hbe⟩)
    rw [e]
    exact mul_lt_mul_of_pos_left (hinc i hi.1 b hb' (lt_of_le_of_ne hil hi.2)) hb0
  by_cases hz : w (c i) = 0
  · rw [hz,zero_mul]; exact mul_pos hb0 (hg b hb')
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left (hgap i hi.1 b hb') (lt_of_le_of_ne zero_le (Ne.symm hz)))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (value_gap hw hu (hc i hi.1) (hc b hb') e) zero_le


omit [CharZero E] in
theorem degree_floor (hw : Place.Base K w) (hu : 1 < w u) (ht : 1 < w t)
    (he : w t ^ j = w u)
    {F : Type} [Field F] [Algebra F E] (hF : ∀ a : F, algebraMap F E a ∈ K⟮u⟯)
    {P : F[X]} (hn : P ≠ 0) (hp : aeval t P = 0) : j ≤ P.natDegree := by
  by_contra! hd
  rw [aeval_eq_sum_range] at hp
  simp only [Algebra.smul_def] at hp
  refine single_term hw hu (I := Finset.range (P.natDegree+1))
    (c := fun i => algebraMap F E (P.coeff i)) (g := fun i => t^i)
    (fun _ _ => hF _) ⟨P.natDegree,Finset.mem_range.mpr (Nat.lt_succ_self _),
      (map_ne_zero_iff _ (algebraMap F E).injective).mpr (leadingCoeff_ne_zero.mpr hn)⟩
    (fun i _ => by rw [map_pow]; exact pow_pos (zero_lt_one.trans ht) _) ?_ ?_ hp
  · intro i _ b _ hib
    rw [map_pow,map_pow]
    exact pow_lt_pow_right₀ ht hib
  intro i hi b _
  rw [map_pow,map_pow,← he,← pow_add]
  have := Finset.mem_range.mp hi
  exact pow_lt_pow_right₀ ht (by omega)

omit [CharZero E] in
theorem forced_irred (hw : Place.Base K w) (hu : 1 < w u) (ht : 1 < w t)
    (he : w t ^ j = w u)
    {F : Type} [Field F] [Algebra F E] (hF : ∀ a : F, algebraMap F E a ∈ K⟮u⟯)
    {P : F[X]} (hn : P ≠ 0) (hp : aeval t P = 0) (hd : P.natDegree ≤ j) : Irreducible P := by
  have h : IsIntegral F t := (show IsAlgebraic F t from ⟨P,hn,hp⟩).isIntegral
  have hdeg := degree_floor hw hu ht he hF (minpoly.ne_zero h) (minpoly.aeval F t)
  obtain ⟨q,eq⟩ := minpoly.dvd F t hp
  rw [eq] at hn hd ⊢
  have hq := right_ne_zero_of_mul hn
  rw [natDegree_mul (minpoly.ne_zero h) hq] at hd
  have hun : IsUnit q := isUnit_iff_degree_eq_zero.mpr (by
    rw [degree_eq_natDegree hq, show q.natDegree = 0 by omega]; rfl)
  exact (associated_mul_unit_right _ _ hun).irreducible_iff.mp (minpoly.irreducible h)

end StanleyM3.HFT.Low
