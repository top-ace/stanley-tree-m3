module
public import StanleyM3.HighCol.Binary
public import StanleyM3.Path.Main

/-! The larger varying index, §2. The only input besides a centroid
comparison is constancy of the counts outside the candidate interval.
In particular the proof does not assume that any nonlinear layer is common. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open RTree StanleyM3.Path
open M3 (Pair Comparison Common)
open scoped Classical

variable {a m s c d r k j : ℕ} {l h u v : Multiset RTree}

theorem outside_common (q : Pair a m s l h u v) (hd : 0 < d) (hdr : d < r) (ha : a = r+d)
    (hc : Outside (l+h) d r) : Common (l+h) (fun x => number x r) := by
  have ho (z : RTree) (hz : z ∈ l+h) : z.order = r+d := (q.maximal z hz).trans ha
  have lim (z : RTree) (hz : z ∈ l+h) : number z r ≤ 1 :=
    at_most_one (by rw [ho z hz]; omega)
  obtain ⟨w, hL, hR⟩ := entry_rows q d
  have hb (b : ℕ) := binary hd hdr ho hc b
  have hb' (b : ℕ) : Extremal (entry d) (h+l) (fun z => number z r = b) (fun _ => 1) := by
    rw [add_comm]
    exact hb _
  apply q.cross_common
  intro x hx y hy
  by_contra he
  change number x r ≠ number y r at he
  have h1 := hL.single (hb (number x r)) hy (Ne.symm he)
  have h2 := hR.single (hb' (number y r)) hx he
  have hm := q.three
  obtain ⟨z, hz, hn⟩ : ∃ z ∈ h, number z r ≠ number y r := by
    by_contra! hh
    rw [Multiset.filter_eq_self.mpr hh, q.lenR] at h2
    omega
  have h3 := hL.single (hb (number y r)) hz hn
  have hl := lim x (Multiset.mem_add.mpr (.inl hx))
  have hr := lim y (Multiset.mem_add.mpr (.inr hy))
  have hf : l.filter (fun z => ¬number z r = number x r) =
      l.filter (fun z => number z r = number y r) := by
    apply Multiset.filter_congr
    intro z hz'
    have := lim z (Multiset.mem_add.mpr (.inl hz'))
    omega
  have hcard := congrArg Multiset.card (Multiset.filter_add_not (fun z => number z r = number x r) l)
  rw [Multiset.card_add, hf, q.lenL] at hcard
  omega

/-- Lemma (highcol). A varying high count forces variation below its
complementary index, provided all larger counts agree. -/
theorem highcol (q : Comparison a m s c l h u v)
    (hr : r < a) (hh : a < 2*r)
    (hc : ∀ j, j < a-r ∨ r < j → Common (l+h) (fun x => number x j)) :
    Common (l+h) (fun x => number x r) :=
  outside_common q.toPair (d := a-r) (by omega) (by omega) (by omega) hc

theorem highcol_impossible (q : Comparison a m s c l h u v)
    (hr : r < a) (hh : a < 2*r) (hk : a-r ≤ k)
    (hlo : ∀ j, 0 < j → j < k → Common (l+h) (fun x => number x j))
    (hhi : ∀ j, r < j → j < a → Common (l+h) (fun x => number x j))
    (hv : ¬Common (l+h) (fun x => number x r)) : False := by
  apply hv (highcol q hr hh ?_)
  intro j hj
  by_cases h0 : j = 0
  · subst j
    intro x _ y _
    exact (number_at_zero x).trans (number_at_zero y).symm
  by_cases hj' : a ≤ j
  · intro x hx y hy
    exact (number_eq_zero ((q.maximal x hx).trans_le hj')).trans
      (number_eq_zero ((q.maximal y hy).trans_le hj')).symm
  rcases hj with hi | hi
  · exact hlo _ (by omega) (by omega)
  exact hhi _ hi (by omega)

end StanleyM3.HighCol
