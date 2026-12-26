module
public import StanleyM3.M3.Raise

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical

/-- One matched class and a short annihilating list of all other labels.
The list can contain repetitions. One occurrence of a repeated *other*
label is dropped so there are enough positive power sums left. -/
structure ClassSplit (f : RTree → R) (l h : Multiset RTree) where
  base : RTree
  ls : Multiset RTree
  hs : Multiset RTree
  lt : Multiset RTree
  ht : Multiset RTree
  mask : Multiset R
  onL : base ∈ ls
  left : l = ls+lt
  right : h = hs+ht
  sizes : ls.card = hs.card
  extra : 2 ≤ ht.card
  degree : mask.card+1 = ht.card
  same : ∀ y ∈ ls+hs, f y = f base
  hit : ∀ y ∈ lt+ht, f y ∈ mask
  off : f base ∉ mask
  actual : ∀ z ∈ mask, ∃ y ∈ h, f y = z

theorem class_split {f : RTree → R}
    (hm : l.map f = h.map f) (hn : ¬Common (l+h) f) (hd : ¬(l.map f).Nodup) :
    Nonempty (ClassSplit f l h) := by
  rw [Multiset.nodup_iff_count_le_one] at hd
  push Not at hd
  obtain ⟨b,hb⟩ := hd
  have hv : ∃ x ∈ l, f x ≠ b := by
    by_contra! bad
    apply hn
    have all (z) (hz : z ∈ l+h) : f z = b := by
      have h₀ : f z ∈ l.map f := by
        rcases Multiset.mem_add.mp hz with h|h
        · exact Multiset.mem_map_of_mem _ h
        rw [hm]; exact Multiset.mem_map_of_mem _ h
      obtain ⟨y,hy,he⟩ := Multiset.mem_map.mp h₀
      exact he.symm.trans (bad y hy)
    exact fun x hx y hy => (all _ hx).trans (all _ hy).symm
  obtain ⟨x,hx,hne⟩ := hv
  let p := fun z : R => z = f x
  let neg := fun z : R => ¬p z
  let s := l.filter (p ∘ f)
  let t := h.filter (p ∘ f)
  let u := l.filter (neg ∘ f)
  let v := h.filter (neg ∘ f)
  have hmap (p : R → Prop) [DecidablePred p] :
      (l.filter (p ∘ f)).map f = (h.filter (p ∘ f)).map f := by
    rw [← Multiset.filter_map,← Multiset.filter_map,hm]
  have hs : s.card = t.card := by
    simpa only [Multiset.card_map,s,t] using congrArg Multiset.card (hmap p)
  have hmv : u.map f = v.map f := hmap neg
  have hc : 1 < (v.map f).count b := by
    change 1 < ((h.filter (neg ∘ f)).map f).count b
    rw [← Multiset.filter_map,Multiset.count_filter,ite_eq_left (show neg b from hne.symm),← hm]
    exact hb
  obtain ⟨w,hw⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp
    (show 0 < (v.map f).count b by omega))
  rw [hw,Multiset.count_cons_self] at hc
  have hw' : b ∈ w := Multiset.count_pos.mp (by omega)
  have hc' := congrArg Multiset.card hw
  rw [Multiset.card_map,Multiset.card_cons] at hc'
  have := Multiset.card_pos_iff_exists_mem.mpr ⟨b,hw'⟩
  refine ⟨⟨x,s,t,u,v,w,Multiset.mem_filter.mpr ⟨hx,rfl⟩,(Multiset.filter_add_not (p ∘ f) l).symm,
    (Multiset.filter_add_not (p ∘ f) h).symm,hs,by omega,hc'.symm,?_,?_,?_,?_⟩⟩
  · intro y hy
    rcases Multiset.mem_add.mp hy with hy|hy <;> exact (Multiset.mem_filter.mp hy).2
  · intro y hy
    have h₀ : f y ∈ v.map f := by
      rcases Multiset.mem_add.mp hy with hy|hy
      · rw [← hmv];exact Multiset.mem_map_of_mem _ hy
      exact Multiset.mem_map_of_mem _ hy
    rw [hw,Multiset.mem_cons] at h₀
    exact h₀.elim (fun e => e.symm ▸ hw') id
  · intro he
    have h₀ : f x ∈ v.map f := by rw [hw]; exact Multiset.mem_cons_of_mem he
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp h₀
    exact (Multiset.mem_filter.mp hz).2 he
  intro z hz
  have h₀ : z ∈ v.map f := by rw [hw];exact Multiset.mem_cons_of_mem hz
  obtain ⟨y,hy,e⟩ := Multiset.mem_map.mp h₀
  exact ⟨y,(Multiset.mem_filter.mp hy).1,e⟩

end StanleyM3.M3
