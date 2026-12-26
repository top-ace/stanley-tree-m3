module
public import StanleyM3.HighCol.BinaryLimit

/-! Packing bounds for the first and last varying columns. In the presence
of the complementary position, every last-column subtree lies in that
unique large subtree. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open RTree StanleyM3.Path Centroid
open M3 (Pair Comparison Common)
variable {a m s c k r j b : ℕ} {l h u v : Multiset RTree} {x y : Fin m → RTree}
variable {z : RTree} {A β : ℚ}

theorem single_outer (h : number z b = 1) (j : ℕ) :
    ∃ w ∈ descendants z, w.order = b ∧ nested z b j = number w j := by
  obtain ⟨w, hw, ho⟩ := number_pos.mp (h.symm ▸ Nat.zero_lt_one)
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hw
  have hn : (s.map order).count b = 0 := by
    rw [number, countOrder, hs, Multiset.map_cons, ho, Multiset.count_cons_self] at h
    omega
  have hz : pairsIn s b j = 0 := by
    apply Multiset.sum_eq_zero
    intro n hn'
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hn'
    exact ite_eq_right fun he => Multiset.count_eq_zero.mp hn (Multiset.mem_map.mpr ⟨t, ht, he.symm⟩)
  refine ⟨w, hw, ho, ?_⟩
  rw [nested, hs, pairsIn, Multiset.map_cons, Multiset.sum_cons, ite_eq_left ho.symm]
  exact (congrArg (number w j + ·) hz).trans (add_zero _)

theorem packed_inside (h : number z b = 1) (hr : 0 < r) (hrb : r < b)
    (ha : z.order ≤ b+r) : number z r * r < b := by
  obtain ⟨w, _, ho, he⟩ := single_outer h r
  rw [forced_nesting hr hrb ha, h, one_mul] at he
  rw [he]
  exact (packing w r).trans_eq ho

theorem rank_member (hm : 0 < m) (hi : Function.Injective (counts x j)) :
    ∃ i, m-1 ≤ number (x i) j := by
  by_contra! hh
  let f : Fin m → Fin (m-1) := fun i => ⟨number (x i) j, hh i⟩
  have hf : Function.Injective f :=
    fun i i' he => hi (congrArg Nat.cast (show number (x i) j = number (x i') j from
      congrArg Fin.val he))
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  omega

theorem Paired.k_bound (p : Paired k l h x y) (q : Pair a m s l h u v) :
    (m-1)*k < a := by
  obtain ⟨i, hi⟩ := rank_member (by have := q.three; omega) p.counts_injective
  exact (Nat.mul_le_mul_right k hi).trans_lt
    ((packing (x i) k).trans_eq (q.left _ (p.mem_left i)))

theorem Paired.r_bound (p : Paired k l h x y) (q : Pair a m s l h u v)
    (hkr : k < r) (hra : r < a-k) (hβ : β ≠ 0)
    (he : ∀ i, counts x r i = A + β * counts x k i) :
    (m-1)*r < a ∧ ((∀ i, number (x i) (a-k) = 1) → (m-1)*r < a-k) := by
  have hi : Function.Injective (counts x r) := by
    intro i j hh
    rw [he i, he j, add_right_inj] at hh
    exact p.counts_injective (mul_left_cancel₀ hβ hh)
  obtain ⟨i, hh⟩ := rank_member (by have := q.three; omega) hi
  have ho := q.left _ (p.mem_left i)
  exact ⟨(Nat.mul_le_mul_right r hh).trans_lt ((packing (x i) r).trans_eq ho),
    fun hn => (Nat.mul_le_mul_right r hh).trans_lt
      (packed_inside (hn i) (by omega) hra (by omega))⟩

theorem Endpoints.affine_bound (e : Endpoints a k r (l+h))
    (p : Paired k l h x y) (q : Pair a m s l h u v)
    (he : ∀ i, counts x r i = A + β * counts x k i ∧ counts y r i = A + β * counts x k i) :
    β ≠ 0 ∧ (m-1)*r < a ∧ ((∀ i, number (x i) (a-k) = 1) → (m-1)*r < a-k) := by
  have hβ : β ≠ 0 := by
    intro hz
    have ha (z) (hz' : z ∈ l+h) : (label r z : ℚ) = A := by
      rcases Multiset.mem_add.mp hz' with hl | hr
      · obtain ⟨i, rfl⟩ := p.exists_left hl
        exact (he i).1.trans (by rw [hz, zero_mul, add_zero])
      obtain ⟨i, rfl⟩ := p.swap.exists_left hr
      exact (he i).2.trans (by rw [hz, zero_mul, add_zero])
    exact e.varying fun z hz w hw => Nat.cast_injective ((ha z hz).trans (ha w hw).symm)
  exact ⟨hβ, p.r_bound q e.distinct e.last hβ (fun i => (he i).1)⟩

end StanleyM3.HighCol
