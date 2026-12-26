module
public import StanleyM3.M3.Pass

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

/-- An initial interval of common layers and marks excludes every direct
smaller branch at a position in this interval. -/
theorem Pair.prepared (q : Pair a m s l h u v) (hl : Layers (l+h) k)
    (hm : Marked a (l+h) k) : Prepared a (a-k) l h u v := by
  suffices aux : ∀ i ≤ k, Prepared a (a-i) l h u v from aux k le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.sub_zero]
    refine ⟨?_, fun j hj => hl j (by omega), fun j hj => hm j (by omega)⟩
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (fun h => (q.smallL _ h).le) (fun h => (q.smallR _ h).le)
  | succ i ih =>
    intro hi
    refine ⟨fun x hx => ?_,fun j hj => hl _ (by omega),fun j hj => hm _ (by omega)⟩
    have e := Connected.small_below q (ih (by omega)) x hx
    omega

theorem Prepared.barrier (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hr : r < a) (he : u ≠ v) : s < r ∧ m = 3 := by
  have ht := q.three
  by_contra! hn
  have hb : r ≤ s ∨ 4 ≤ m := by omega
  clear hn
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hz : r = 0
    · have := (q.room hp.layers).2
      omega
    exact ih (r-1) (by omega) (hp.pass q hr he (hb.imp_right Or.inl)) (by omega) (by omega)

theorem Comparison.small_lt (q : Comparison a m s c l h u v) : s < c := by
  by_cases he : u = v
  · exact q.lt_of_common he
  exact ((q.startH he).1.barrier q.toPair q.smaller he).1

theorem Comparison.three_of_ne (q : Comparison a m s c l h u v) (he : u ≠ v) : m = 3 :=
  ((q.startH he).1.barrier q.toPair q.smaller he).2

theorem Comparison.active (q : Comparison a m s c l h u v) (he : u ≠ v) (hk : 0 < k)
    (hl : Layers (l+h) k) (hm : Marked a (l+h) k) : s < a-k :=
  ((q.prepared hl hm).barrier q.toPair (by have := q.pos;omega) he).1

/-- The global reduction, including both alternatives of the master bound. -/
theorem Comparison.master (q : Comparison a m s c l h u v) (hl : Layers (l+h) k) :
    s < c ∧ c < a ∧ m*k ≤ gap l h u v ∧
    ((u = v ∧ Starts (gap l h u v) ((l.map P).sum-(h.map P).sum) ∧ gap l h u v < a) ∨
     (u ≠ v ∧ m = 3 ∧ Starts (gap l h u v) (forest u-forest v) ∧ gap l h u v < s)) := by
  refine ⟨q.small_lt,q.smaller,(q.room hl).1,?_⟩
  by_cases e : u = v
  · refine .inl ⟨e,?_,q.gap_lt⟩
    unfold gap discrepancy
    rw [ite_eq_left e]
    exact starts (sub_ne_zero.mpr (q.big_first e).1)
  exact .inr ⟨e,q.three_of_ne e,(q.gap_small e).2,(q.gap_small e).1⟩

end StanleyM3.M3
