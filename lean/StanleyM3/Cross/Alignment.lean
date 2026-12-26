module
public import StanleyM3.Cross.Match

/-! Index the two lists by their distinct upper trees. The prime 1+z tests
whether the paired labels differ, so the test gives the same answer throughout. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

open Finset

theorem aligned_list (he : l.map (kind k) = h.map (kind k)) :
    ∃ t : Multiset (RTree × RTree), t.map Prod.fst = l ∧ t.map Prod.snd = h ∧
      ∀ z ∈ t, kind k z.1 = kind k z.2 := by
  induction l using Multiset.induction_on generalizing h with
  | empty =>
    have hh := congrArg Multiset.card he
    simp at hh
    exact ⟨0, by simp, by rw [Multiset.map_zero, (Multiset.card_eq_zero.mp hh.symm)], by simp⟩
  | @cons x l ih =>
    have hx : kind k x ∈ h.map (kind k) := by rw [← he]; simp
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp hx
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons, Multiset.map_cons, hxy, Multiset.cons_inj_right] at he
    obtain ⟨t, hl, hs, ht⟩ := ih he
    refine ⟨(x,y) ::ₘ t, by simp [hl], by simp [hs], ?_⟩
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact hxy.symm
    exact ht z hz

structure Aligned (k : ℕ) (l h : Multiset RTree) (x y : Fin m → RTree) : Prop where
  left : univ.val.map x = l
  right : univ.val.map y = h
  same : ∀ i, kind k (y i) = kind k (x i)
  unique : Function.Injective (kind k ∘ x)

theorem Mixed.align (q : Mixed a m s c k l h u v) :
    ∃ x y : Fin m → RTree, Aligned k l h x y := by
  obtain ⟨he,hn⟩ := q.matching
  obtain ⟨t, h1, h2, ht⟩ := aligned_list he
  have hc : t.toList.length = m := by
    rw [Multiset.length_toList, ← Multiset.card_map Prod.fst, h1, q.lenL]
  clear q
  subst m
  let g := t.toList.get
  have hg : univ.val.map g = t := by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hl : univ.val.map (Prod.fst ∘ g) = l := by rw [← Multiset.map_map, hg, h1]
  have hr : univ.val.map (Prod.snd ∘ g) = h := by rw [← Multiset.map_map, hg, h2]
  refine ⟨Prod.fst ∘ g, Prod.snd ∘ g, hl, hr, ?_, ?_⟩
  · intro i
    exact (ht (g i) (by rw [← hg]; exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _)))).symm
  rw [← hl, Multiset.map_map] at hn
  exact fun i j => Multiset.inj_on_of_nodup_map hn i (mem_val.mpr (mem_univ _))
    j (mem_val.mpr (mem_univ _))

variable {x y : Fin m → RTree} {i j : Fin m}

theorem Aligned.swap (p : Aligned k l h x y) : Aligned k h l y x :=
  ⟨p.right,p.left,fun i => (p.same i).symm,fun i j e =>
    p.unique (by simpa only [Function.comp_apply,p.same] using e)⟩

theorem Aligned.mem_left (p : Aligned k l h x y) (i : Fin m) : x i ∈ l := by
  rw [← p.left]
  exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _))

theorem Aligned.mem_right (p : Aligned k l h x y) (i : Fin m) : y i ∈ h := p.swap.mem_left i

theorem Aligned.off (p : Aligned k l h x y) (hne : j ≠ i) :
    kind k (y j) ≠ kind k (x i) := by rw [p.same]; exact p.unique.ne hne

theorem Aligned.cover_left (p : Aligned k l h x y) {z : RTree} (hz : z ∈ l) :
    ∃ i, x i = z := by
  rw [← p.left] at hz
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hz
  exact ⟨i,hi⟩

theorem Aligned.cover_right (p : Aligned k l h x y) {z : RTree} (hz : z ∈ h) :
    ∃ i, y i = z := p.swap.cover_left hz

def Same (k : ℕ) (x y : Fin m → RTree) := ∀ i, tag k (y i) = tag k (x i)
def Different (k : ℕ) (x y : Fin m → RTree) := ∀ i, tag k (y i) ≠ tag k (x i)

theorem Mixed.tag_test (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y) (i : Fin m) :
    1+p (a-k) ∣ (cross (line a k) h (x i)).trailingCoeff ↔ tag k (y i) ≠ tag k (x i) := by
  rw [HighCol.prime_cross_iff (op _)]
  constructor
  · rintro ⟨z,hz,hd⟩
    obtain ⟨he,hn⟩ := (q.tag_divides (p₀.mem_left i) hz).mp hd
    obtain ⟨j,rfl⟩ := p₀.cover_right hz
    rwa [show j = i by by_contra h; exact p₀.off h he] at hn
  exact fun hn => ⟨y i,p₀.mem_right i,(q.tag_divides (p₀.mem_left i) (p₀.mem_right i)).mpr
    ⟨p₀.same i,hn⟩⟩

theorem Mixed.dichotomy (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y) :
    Same k x y ∨ Different k x y := by
  obtain ⟨w,b⟩ := q.account
  by_cases ht : Same k x y
  · exact Or.inl ht
  unfold Same at ht
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  refine Or.inr (fun j => ?_)
  rw [← q.tag_test p₀ j,(q.rows b).1.common _ (p₀.mem_left j) _ (p₀.mem_left i),
    q.tag_test p₀ i]
  exact hi

end StanleyM3.Cross
