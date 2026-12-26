module
public import StanleyM3.HighCol.LabelForms
public import StanleyM3.Moments.Ratios

/-! Pair two branch lists by their count labels, independently of the
chosen enumeration. Transfer the recovered factor multisets to a balanced
off-diagonal array. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree Finset StanleyM3.Path
open scoped Classical
variable {α : Type} {m a k n : ℕ} {l h : Multiset α} {b : α → ℕ}
variable {f : α → R[X]} {x y : Fin m → α}

theorem align (he : l.map b = h.map b) :
    ∃ t : Multiset (α × α), t.map Prod.fst = l ∧ t.map Prod.snd = h ∧
      ∀ z ∈ t, b z.1 = b z.2 := by
  induction l using Multiset.induction_on generalizing h with
  | empty =>
    have hh := congrArg Multiset.card he
    simp at hh
    exact ⟨0, by simp, by rw [Multiset.map_zero, (Multiset.card_eq_zero.mp hh.symm)], by simp⟩
  | @cons x l ih =>
    have hx : b x ∈ h.map b := by rw [← he]; simp
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp hx
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons, Multiset.map_cons, hxy, Multiset.cons_inj_right] at he
    obtain ⟨t, hl, hs, ht⟩ := ih he
    refine ⟨(x,y) ::ₘ t, by simp [hl], by simp [hs], ?_⟩
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact hxy.symm
    exact ht z hz

structure Listing (b : α → ℕ) (l h : Multiset α) (x y : Fin m → α) : Prop where
  left : univ.val.map x = l
  right : univ.val.map y = h
  same : ∀ i, b (y i) = b (x i)
  unique : Function.Injective (b ∘ x)

theorem aligned (hm : l.card = m) (he : l.map b = h.map b) (hn : (l.map b).Nodup) :
    ∃ x y : Fin m → α, Listing b l h x y := by
  obtain ⟨t, h1, h2, ht⟩ := align he
  have hc : t.toList.length = m := by
    rw [Multiset.length_toList, ← Multiset.card_map Prod.fst, h1, hm]
  clear hm
  subst m
  let g := t.toList.get
  have hg : univ.val.map g = t := by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hl : univ.val.map (Prod.fst ∘ g) = l := by rw [← Multiset.map_map, hg, h1]
  refine ⟨Prod.fst ∘ g, Prod.snd ∘ g, hl, by rw [← Multiset.map_map, hg, h2], ?_, ?_⟩
  · intro i
    exact (ht (g i) (by rw [← hg]; exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _)))).symm
  rw [← hl, Multiset.map_map] at hn
  exact fun i j => Multiset.inj_on_of_nodup_map hn i (mem_val.mpr (mem_univ _))
    j (mem_val.mpr (mem_univ _))

theorem Listing.swap (p : Listing b l h x y) : Listing b h l y x :=
  ⟨p.right, p.left, fun i => (p.same i).symm, fun i j e =>
    p.unique (by simpa only [Function.comp_apply, p.same] using e)⟩

theorem Listing.mem_left (p : Listing b l h x y) (i : Fin m) : x i ∈ l := by
  rw [← p.left]
  exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _))

theorem Listing.mem_right (p : Listing b l h x y) (i : Fin m) : y i ∈ h := p.swap.mem_left i

theorem Listing.labels_ne (p : Listing b l h x y) {i j : Fin m} (hne : j ≠ i) :
    b (y j) ≠ b (x i) := by rw [p.same]; exact p.unique.ne hne

theorem Listing.off (p : Listing b l h x y) (f : α → R[X]) (i : Fin m) :
    family f b h (x i) = Moments.offRow (fun i j => normalized f b (x i) (y j)) i := by
  rw [family, ← p.right, Multiset.filter_map, Multiset.map_map]
  have hf : univ.val.filter ((fun z => b z ≠ b (x i)) ∘ y) = (univ.erase i).val := by
    change (univ.filter ((fun z => b z ≠ b (x i)) ∘ y)).val = _
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, Function.comp_apply, p.same]
    exact p.unique.ne_iff
  rw [hf]
  rfl

theorem off_sum {β : Type} (M : Fin m → Fin m → β) :
    (∑ i, Moments.offRow M i) + (∑ i, ({M i i} : Multiset β)) =
      ∑ i, ∑ j, ({M i j} : Multiset β) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_erase_add _ _ (mem_univ i)]
  congr 1
  exact (Multiset.sum_map_singleton ((univ.erase i).val.map (M i))).symm.trans
    (by rw [Multiset.map_map]; rfl)

theorem balanced_of_rows {β : Type} (hm : 0 < m) (M : Fin m → Fin m → β)
    (h1 : ∀ i j, Moments.offRow M i = Moments.offRow M j)
    (h2 : ∀ i j, Moments.offRow (fun i j => M j i) i = Moments.offRow (fun i j => M j i) j) :
    Moments.balanced M := by
  let z : Fin m := ⟨0, hm⟩
  have he : (∑ i, Moments.offRow M i) = ∑ i, Moments.offRow (fun i j => M j i) i := by
    apply add_right_cancel (b := ∑ i, ({M i i} : Multiset β))
    rw [off_sum M, off_sum (fun i j => M j i), sum_comm]
  have hr := sum_congr (s₁ := univ) rfl (fun i _ => h1 i z)
  have hc := sum_congr (s₁ := univ) rfl (fun i _ => h2 i z)
  rw [hr, hc, sum_const, sum_const, card_univ, Fintype.card_fin] at he
  have hh : Moments.offRow M z = Moments.offRow (fun i j => M j i) z := by
    apply Multiset.ext.mpr
    intro b
    classical
    exact (Nat.mul_right_inj hm.ne').mp (by simp only [← Multiset.count_nsmul, he])
  exact ⟨_, fun i => ⟨h1 i z, (h2 i z).trans hh.symm⟩⟩

theorem Listing.balanced (p : Listing b l h x y) (hm : 0 < m)
    (hl : Rows f l h n) (hr : Rows f h l n) (ha : Separated f (l+h) b) :
    Moments.balanced (fun i j => normalized f b (x i) (y j)) := by
  have ha' : Separated f (h+l) b := by rw [add_comm]; exact ha
  apply balanced_of_rows hm
  · intro i j
    rw [← p.off, ← p.off]
    exact hl.families ha (p.mem_left i) (p.mem_left j)
  intro i j
  have he : (fun i j => normalized f b (x j) (y i)) =
      (fun i j => normalized f b (y i) (x j)) := by
    funext i j
    exact normalized_symm f b (y i) (x j)
  rw [he, ← p.swap.off, ← p.swap.off]
  exact hr.families ha' (p.mem_right i) (p.mem_right j)

end StanleyM3.HighCol
