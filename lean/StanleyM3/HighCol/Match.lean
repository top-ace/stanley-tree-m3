module
public import StanleyM3.HighCol.Families

/-! Once one label is shared, uniform counts on the opposite side give
the same support on both sides. Testing the least class then makes all
labels simple and forces equality of the two multisets. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial
open scoped Classical
variable {α : Type} {f : α → R[X]} {l h : Multiset α} {x y z : α}
variable {b : α → ℕ} {w : ℕ}

theorem Rows.cover (q : Rows f l h w) (a : Separated f (l+h) b)
    (hx : x ∈ l) (hy : y ∈ h) (he : b x = b y) : l.map b ⊆ h.map b := by
  intro c hc
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hc
  apply Multiset.count_pos.mp
  rw [q.equal_counts a hz hx, he]
  exact Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hy)

theorem Rows.simple (q : Rows f l h w) (q' : Rows f h l w)
    (a : Separated f (l+h) b) (hx : x ∈ l) (hy : y ∈ h) (he : b x = b y)
    (hv : ¬∀ x ∈ l+h, ∀ y ∈ l+h, b x = b y) :
    (l.map b).Nodup := by
  have a' : Separated f (h+l) b := by rw [add_comm]; exact a
  have hl := q.cover a hx hy he
  have hr := q'.cover a' hy hx he.symm
  have hs : (l+h).toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inl hx))⟩
  obtain ⟨u, hu, hm⟩ := Finset.exists_min_image _ b hs
  have hmin (i : α) (hi : i ∈ l+h) : b u ≤ b i := hm i (Multiset.mem_toFinset.mpr hi)
  have hall (i : α) (hi : i ∈ l+h) : b i ∈ h.map b := by
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact hl (Multiset.mem_map_of_mem _ hi)
    exact Multiset.mem_map_of_mem _ hi
  obtain ⟨v, hvt, hv'⟩ : ∃ v ∈ h, b v ≠ b u := by
    by_contra! hh
    apply hv
    have hy' (i : α) (hi : i ∈ l+h) : b i = b u := by
      obtain ⟨v, hv, e⟩ := Multiset.mem_map.mp (hall i hi)
      exact e.symm.trans (hh v hv)
    exact fun i hi j hj => (hy' i hi).trans (hy' j hj).symm
  have ht := q.single (a.minimum hmin) hvt hv'
  have ht' : (l.map b).count (b u) ≤ 1 := by
    rw [Multiset.count_map]
    exact (congrArg Multiset.card (Multiset.filter_congr (fun _ _ => eq_comm))).trans_le ht
  obtain ⟨u', hu', he'⟩ := Multiset.mem_map.mp (hall _ (Multiset.mem_toFinset.mp hu))
  apply Multiset.nodup_iff_count_le_one.mpr
  intro c
  by_cases hc : c ∈ l.map b
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp (hl hc)
    rw [q'.equal_counts a' hi hu', he']
    exact ht'
  rw [Multiset.count_eq_zero.mpr hc]
  exact Nat.zero_le _

theorem Rows.matching (q : Rows f l h w) (q' : Rows f h l w)
    (a : Separated f (l+h) b) (hx : x ∈ l) (hy : y ∈ h) (he : b x = b y)
    (hv : ¬∀ x ∈ l+h, ∀ y ∈ l+h, b x = b y) :
    l.map b = h.map b ∧ (l.map b).Nodup := by
  have a' : Separated f (h+l) b := by rw [add_comm]; exact a
  have hv' : ¬∀ x ∈ h+l, ∀ y ∈ h+l, b x = b y := by rw [add_comm]; exact hv
  have hl := q.simple q' a hx hy he hv
  have hr := q'.simple q a' hy hx he.symm hv'
  refine ⟨Multiset.ext.mpr ?_, hl⟩
  intro c
  by_cases hc : c ∈ l.map b
  · exact (Multiset.count_eq_one_of_mem hl hc).trans
      (Multiset.count_eq_one_of_mem hr (q.cover a hx hy he hc)).symm
  exact (Multiset.count_eq_zero.mpr hc).trans
    (Multiset.count_eq_zero.mpr (fun h => hc (q'.cover a' hy hx he.symm h))).symm

end StanleyM3.HighCol
