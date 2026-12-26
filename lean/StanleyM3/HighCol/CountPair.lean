module
public import StanleyM3.HighCol.Shared

/-! Entry points for the matched counts lemma and the reduction from a
varying single-edge table to the least and greatest varying indices. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open RTree StanleyM3.Path
open M3 (Comparison Common)
open scoped Classical

variable {a m s c k r j : ℕ} {l h u v t : Multiset RTree}

/-- Lemma (countpair). The paired arrays retain both input multisets.
The ratio law holds for every coordinate, including constant columns. -/
theorem countpair (q : Comparison a m s c l h u v) (hmin : Least a k (l+h)) :
    ∃ x y : Fin m → RTree, Paired k l h x y := by
  obtain ⟨w, ε, η, b⟩ := q.book (label_free hmin.pos hmin.half) hmin.complement
  exact countpair_of_shared q.toPair hmin b (shared_label q hmin b)

/-- A varying table must have distinct extremal varying positions. -/
structure Endpoints (a k r : ℕ) (t : Multiset RTree) : Prop extends Least a k t where
  distinct : k < r
  last : r < a-k
  varying : ¬ Common t (label r)
  above : ∀ j, r < j → Common t (label j)

theorem varying_pair (hn : ¬Common t (label r)) :
    ∃ x ∈ t, ∃ y ∈ t, number y r < number x r := by
  by_contra! h
  exact hn (fun x hx y hy => le_antisymm (h x hx y hy) (h y hy x hx))

theorem endpoints (q : Comparison a m s c l h u v) (hn : ¬Table (l+h) a) :
    ∃ k r, Endpoints a k r (l+h) := by
  let bad := fun i => ¬Common (l+h) (label i)
  let S := (Finset.Ico 1 a).filter bad
  have hs : S.Nonempty := by
    unfold Table at hn
    push Not at hn
    obtain ⟨j, hj, hj', he⟩ := hn
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, hj'⟩, he⟩⟩
  let k := S.min' hs
  let r := S.max' hs
  have hk : k ∈ S := S.min'_mem hs
  have hr : r ∈ S := S.max'_mem hs
  obtain ⟨hk', hvk⟩ := Finset.mem_filter.mp hk
  obtain ⟨hr', hvr⟩ := Finset.mem_filter.mp hr
  obtain ⟨hp, hka⟩ := Finset.mem_Ico.mp hk'
  obtain ⟨_, hra⟩ := Finset.mem_Ico.mp hr'
  have out (j : ℕ) (hj : j < k ∨ r < j) : Common (l+h) (label j) := by
    by_cases hz : j = 0
    · subst j
      exact fun x _ y _ => (number_at_zero x).trans (number_at_zero y).symm
    by_cases hv : a ≤ j
    · exact fun x hx y hy =>
        (number_eq_zero ((q.maximal x hx).trans_le hv)).trans
        (number_eq_zero ((q.maximal y hy).trans_le hv)).symm
    by_contra h
    have he : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h⟩
    exact hj.elim (fun h => h.not_ge (S.min'_le _ he)) (fun h => h.not_ge (S.le_max' _ he))
  obtain ⟨x, hx, y, hy, hxy⟩ := varying_pair hvr
  obtain ⟨i, hi, hi', _⟩ := negative_index ((q.maximal x hx).trans (q.maximal y hy).symm)
    (hra.trans_eq (q.maximal x hx).symm) hxy (fun j hj => out j hj x hx y hy)
  have hlast : r < a-k := by
    by_contra! h0
    exact highcol_impossible q hra (by omega) (show a-r ≤ k by omega)
      (fun j _ hj => out j (.inl hj)) (fun j hj _ => out j (.inr hj)) hvr
  exact ⟨k, r, ⟨⟨hp, by omega, q.maximal, fun j hj => out j (.inl hj),
    out _ (.inr hlast), hvk⟩, by omega, hlast, hvr, fun j hj => out j (.inr hj)⟩⟩

theorem paired_endpoints (q : Comparison a m s c l h u v) (hn : ¬Table (l+h) a) :
    ∃ k r, Endpoints a k r (l+h) ∧ ∃ x y : Fin m → RTree, Paired k l h x y := by
  obtain ⟨k,r,he⟩ := endpoints q hn
  exact ⟨k,r,he,countpair q he.toLeast⟩

end StanleyM3.HighCol
