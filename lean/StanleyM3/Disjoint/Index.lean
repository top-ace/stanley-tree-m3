module
public import StanleyM3.Disjoint.Linear

/-! Index two lists by a shared set of distinct labels. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open Pairing (bracket)

variable {α : Type} {m : ℕ} {l h : Multiset RTree} {g : RTree → α} {x y : Fin m → RTree}

structure Index (g : RTree → α) (l h : Multiset RTree) (x y : Fin m → RTree) : Prop where
  left : univ.val.map x = l
  right : univ.val.map y = h
  paired : ∀ i, g (y i) = g (x i)
  unique : Function.Injective (g ∘ x)

theorem pairs (he : l.map g = h.map g) :
    ∃ t : Multiset (RTree × RTree), t.map Prod.fst = l ∧ t.map Prod.snd = h ∧
      ∀ z ∈ t, g z.2 = g z.1 := by
  induction l using Multiset.induction_on generalizing h with
  | empty =>
    have hh := congrArg Multiset.card he
    simp at hh
    exact ⟨0, by simp, by rw [Multiset.map_zero, (Multiset.card_eq_zero.mp hh.symm)], by simp⟩
  | @cons x l ih =>
    have hx : g x ∈ h.map g := by rw [← he]; simp
    obtain ⟨y,hy,hxy⟩ := Multiset.mem_map.mp hx
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons,Multiset.map_cons,hxy,Multiset.cons_inj_right] at he
    obtain ⟨t,hl,hs,ht⟩ := ih he
    refine ⟨(x,y) ::ₘ t,by simp [hl],by simp [hs],?_⟩
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl|hz
    · exact hxy
    exact ht z hz

theorem indexing (hm : l.card = m) (he : l.map g = h.map g) (hn : (l.map g).Nodup) :
    ∃ x y : Fin m → RTree, Index g l h x y := by
  obtain ⟨t,h₁,h₂,ht⟩ := pairs he
  have hc : t.toList.length = m := by
    rw [Multiset.length_toList,← Multiset.card_map Prod.fst,h₁,hm]
  clear hm
  subst m
  let z := t.toList.get
  have hz : univ.val.map z = t := by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]
  have hl : univ.val.map (Prod.fst ∘ z) = l := by rw [← Multiset.map_map,hz,h₁]
  refine ⟨Prod.fst ∘ z,Prod.snd ∘ z,hl,by rw [← Multiset.map_map,hz,h₂],?_,?_⟩
  · exact fun i => ht _ (by rw [← hz]; exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i)))
  rw [← hl,Multiset.map_map] at hn
  exact fun i j => Multiset.inj_on_of_nodup_map hn i (mem_val.mpr (mem_univ _))
    j (mem_val.mpr (mem_univ _))

namespace Index
variable (p : Index g l h x y)
include p

theorem swap : Index g h l y x := by
  refine ⟨p.right,p.left,fun i => (p.paired i).symm,?_⟩
  exact fun i j e => p.unique (by simpa only [Function.comp_apply,p.paired] using e)

theorem mem_left (i : Fin m) : x i ∈ l := by
  rw [← p.left]
  exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _))

theorem mem_right (i : Fin m) : y i ∈ h := p.swap.mem_left i

theorem distinct {i j : Fin m} (hij : i ≠ j) : g (y i) ≠ g (x j) := by
  rw [p.paired]; exact p.unique.ne hij

theorem sum {K : Type} [CommRing K] (F : RTree → K) :
    bracket l h F = ∑ i, (F (x i)-F (y i)) := by
  rw [bracket,list_sum p.left,list_sum p.right,Finset.sum_sub_distrib]

end Index
end StanleyM3.Disjoint
