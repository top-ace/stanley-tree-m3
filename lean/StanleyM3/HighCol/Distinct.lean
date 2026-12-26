module
public import StanleyM3.HighCol.Class

/-! Two occurrences in an extremal class would give equal linear parts.
The divided-difference pole test excludes this, even for identical trees.
Only the support of the inter-class linear factors is used. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial
open scoped Classical
variable {α : Type} {f : α → R[X]} {l h t : Multiset α} {x y z : α}
variable {T : α → Prop} {scale : α → ℚ} {w : ℕ} {P : R}

theorem Rows.same_linear (q : Rows f l h w) (a : Extremal f (l+h) T scale)
    (hx : x ∈ l) (hz : z ∈ l) (h1 : T x) (h2 : T z) (hy : y ∈ h) (hn : ¬T y) :
    (f x).coeff 1 = (f z).coeff 1 := by
  by_contra hne
  let D := (f z).coeff 1 - (f x).coeff 1
  have hD : D ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let S := h.filter (fun i => ¬T i)
  let rel (i j : α) := ∃ c : ℚ, 0 < c ∧ form f scale x j = form f scale x i + MvPolynomial.C c * D
  have ht : ∀ ⦃i j k⦄, rel i j → rel j k → rel i k := by
    rintro i j k ⟨c, hc, he⟩ ⟨b, hb, he'⟩
    exact ⟨c+b, add_pos hc hb, by rw [he', he, map_add, add_mul, add_assoc]⟩
  have hi : ∀ i, ¬rel i i := by
    rintro i ⟨c, hc, he⟩
    exact mul_ne_zero (scalar_unit hc).ne_zero hD (add_left_cancel (he.symm.trans (add_zero _).symm))
  have hs : ∀ i ∈ S, ∃ j ∈ S, rel i j := by
    intro i hi
    obtain ⟨hi, hni⟩ := Multiset.mem_filter.mp hi
    obtain ⟨j, hj, hnj, he⟩ := q.transfer a hx hz h1 h2 hi hni
    have hp := a.pos j (Multiset.mem_add.mpr (.inr hj)) hnj
    refine ⟨j, Multiset.mem_filter.mpr ⟨hj, hnj⟩, (scale j)⁻¹, inv_pos.mpr hp, ?_⟩
    rw [he, form, form]
    unfold D
    ring
  have hh : y ∈ S := Multiset.mem_filter.mpr ⟨hy, hn⟩
  simp [no_successors S rel ht hi hs] at hh

theorem Rows.no_repeat (q : Rows f l h w) (a : Extremal f (l+h) T scale)
    (hl : l = x ::ₘ z ::ₘ t) (h1 : T x) (h2 : T z) (hy : y ∈ h) (hn : ¬T y) : False := by
  have hx : x ∈ l := by rw [hl]; simp
  have hz : z ∈ l := by rw [hl]; simp
  have he := q.same_linear a hx hz h1 h2 hy hn
  let P := form f scale x y
  let hit := fun u => ¬T u ∧ P = form f scale x u
  let s := h.filter hit
  let b := h.filter (fun u => ¬hit u)
  have hP : Between f (l+h) T scale P :=
    ⟨x, Multiset.mem_add.mpr (.inl hx), y, Multiset.mem_add.mpr (.inr hy), h1, hn, rfl⟩
  have hp := a.prime _ hP
  have hs : s ≠ 0 := by
    have hm : y ∈ s := Multiset.mem_filter.mpr ⟨hy, hn, rfl⟩
    exact fun e => by simp [e] at hm
  have he' (u : α) : form f scale x u = form f scale z u := by rw [form, form, he]
  apply q.pole hl (show h = s+b from (Multiset.filter_add_not hit h).symm) hp hs
  · intro u hu
    obtain ⟨hu, hnu, e⟩ := Multiset.mem_filter.mp hu
    have hu' : u ∈ l+h := Multiset.mem_add.mpr (.inr hu)
    refine ⟨_, a.pos u hu' hnu, ?_⟩
    rw [e]
    exact a.hit (Multiset.mem_add.mpr (.inl hx)) hu' h1 hnu
  · intro u hu
    obtain ⟨hu, hnu, e⟩ := Multiset.mem_filter.mp hu
    have hu' : u ∈ l+h := Multiset.mem_add.mpr (.inr hu)
    refine ⟨_, a.pos u hu' hnu, ?_⟩
    rw [e, he']
    exact a.hit (Multiset.mem_add.mpr (.inl hz)) hu' h2 hnu
  intro hd
  obtain ⟨u, hu, hdu⟩ := (prime_cross_iff hp).mp hd
  obtain ⟨hu, hu'⟩ := Multiset.mem_filter.mp hu
  apply hu'
  unfold hit
  rw [he']
  exact (a.hit_iff hP (Multiset.mem_add.mpr (.inl hz)) (Multiset.mem_add.mpr (.inr hu))
    h2 (q.separate hz hu)).mp hdu

/-- A distinguished class occurs at most once on the row side provided
some entry on the other side lies outside that class. -/
theorem Rows.single [DecidablePred T] (q : Rows f l h w) (a : Extremal f (l+h) T scale)
    (hy : y ∈ h) (hn : ¬T y) : (l.filter T).card ≤ 1 := by
  by_contra! hcard
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.zero_lt_of_lt hcard)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
  rw [ht, Multiset.card_cons] at hcard
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < t.card by omega)
  obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hz
  have h1 := (Multiset.mem_filter.mp hx).2
  have h2 : T z := (Multiset.mem_filter.mp (show z ∈ l.filter T by
    rw [ht]; exact Multiset.mem_cons_of_mem hz)).2
  have he : l = x ::ₘ z ::ₘ (u + l.filter (fun z => ¬T z)) := by
    calc
      l = l.filter T + l.filter (fun z => ¬T z) := (Multiset.filter_add_not T l).symm
      _ = _ := by rw [ht, hu, Multiset.cons_add, Multiset.cons_add]
  exact q.no_repeat a he h1 h2 hy hn

end StanleyM3.HighCol
