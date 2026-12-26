module
public import StanleyM3.HighCol.Listing
public import StanleyM3.M3.Bookkeeping

/-! A single shared label suffices for the full matched and distinct
conclusion. If the label sets were disjoint, every cross difference would
start at degree one and the common row order would equal the list length. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree Finset StanleyM3.Path
open M3 (Comparison Book)
open scoped Classical

variable {a m s c k w ε η : ℕ} {d : ℕ → ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree}

theorem book_rows (q : M3.Pair a m s l h u v) (b : Book a m s k l h u v d w ε η) :
    Rows (scaled (M3.cost d)) l h w ∧ Rows (scaled (M3.cost d)) h l w := by
  have hs : Signal (difference (scaled (M3.cost d)) l h 1 1) w (-M3.origin a k ε) := by
    have e := b.signal
    rw [M3.core, map_sub, Polynomial.map_sub, factor_image _ q.left, factor_image _ q.right] at e
    simpa only [difference, map_one, mul_one] using e
  have hs' := hs.neg
  rw [← difference_swap] at hs'
  have h0 : (1:R[X]).coeff 0 ≠ 0 := by simp
  have hz (z) (hz : z ∈ l+h) : (-(scaled (M3.cost d) z)).coeff 0 = -M3.origin a k ε := by
    rw [coeff_neg]
    exact congrArg Neg.neg (b.large z hz)
  exact ⟨rows_of_signal hs h0 (fun i hi => hz i (Multiset.mem_add.mpr (.inl hi))),
    rows_of_signal hs' h0 (fun i hi => hz i (Multiset.mem_add.mpr (.inr hi)))⟩

theorem Separated.full_order {α : Type} {b : α → ℕ} {f : α → R[X]}
    {s t : Multiset α} {z : α} (a : Separated f s b) (hz : z ∈ s)
    (ht : ∀ y ∈ t, y ∈ s) (hd : ∀ y ∈ t, b y ≠ b z) :
    (cross f t z).natTrailingDegree = t.card ∧ cross f t z ≠ 0 := by
  induction t using Multiset.induction_on with
  | empty =>
    simp [cross]
  | @cons y t ih =>
    have he := hd y (Multiset.mem_cons_self ..)
    have hy := ht y (Multiset.mem_cons_self ..)
    have hv := a.prime _ ⟨z, hz, y, hy, he, rfl⟩
    have h1 := at_one (F := f y-f z) (by rw [coeff_sub, a.base y hy z hz, sub_self])
    have hn : (f y-f z).coeff 1 ≠ 0 := by
      rw [coeff_sub, ← normalize_eq f he]
      exact mul_ne_zero (diff_unit he).ne_zero hv.ne_zero
    obtain ⟨hh, hh'⟩ := ih (fun x hx => ht _ (Multiset.mem_cons_of_mem hx))
      (fun x hx => hd _ (Multiset.mem_cons_of_mem hx))
    rw [cross_cons, natTrailingDegree_mul (h1.nonzero hn) hh', h1.order hn, hh,
      Multiset.card_cons, add_comm]
    exact ⟨rfl, mul_ne_zero (h1.nonzero hn) hh'⟩

theorem disjoint_weight (q : M3.Pair a m s l h u v) (hmin : Least a k (l+h))
    (b : Book a m s k l h u v (labelCost a k) w ε η)
    (hd : ∀ x ∈ l, ∀ y ∈ h, label k y ≠ label k x) : w = m := by
  obtain ⟨x, hx⟩ := q.exists_left
  have hr := (book_rows q b).1.order x hx
  have hf := hmin.separated.full_order (Multiset.mem_add.mpr (.inl hx))
    (fun y hy => Multiset.mem_add.mpr (.inr hy)) (hd x hx)
  exact hr.symm.trans (hf.1.trans q.lenR)

def counts (x : Fin m → RTree) (j : ℕ) (i : Fin m) : ℚ := number (x i) j

theorem Listing.counts_eq (p : Listing (label k) l h x y) : counts x k = counts y k := by
  funext i
  exact congrArg Nat.cast (p.same i).symm

theorem Listing.counts_injective (p : Listing (label k) l h x y) :
    Function.Injective (counts x k) := by
  intro i j hij
  exact p.unique (Nat.cast_injective hij)

theorem balanced_map {α β : Type} {M : Fin m → Fin m → α} {N : Fin m → Fin m → β}
    (h : Moments.balanced M) (g : α → β) (he : ∀ i j, j ≠ i → g (M i j) = N i j) :
    Moments.balanced N := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s.map g, ?_⟩
  intro i
  constructor
  · rw [← (hs i).1, Moments.offRow, Moments.offRow, Multiset.map_map]
    exact Multiset.map_congr rfl fun j hj => (he i j (mem_erase.mp (mem_val.mp hj)).1).symm
  rw [← (hs i).2, Moments.offRow, Moments.offRow, Multiset.map_map]
  exact Multiset.map_congr rfl fun j hj =>
    (he j i (Ne.symm (mem_erase.mp (mem_val.mp hj)).1)).symm

theorem Listing.ratios_balanced (p : Listing (label k) l h x y)
    (hm : 0 < m) (hl : Rows (freeEntry a k) l h w) (hr : Rows (freeEntry a k) h l w)
    (hmin : Least a k (l+h)) (j : ℕ) :
    Moments.balanced (Moments.entry (counts x k) (counts x j) (counts y j)) := by
  have hh := p.balanced hm hl hr hmin.separated
  apply balanced_map hh (project a k j)
  intro i n hne
  rw [hmin.project_eq (Multiset.mem_add.mpr (.inl (p.mem_left i)))
    (Multiset.mem_add.mpr (.inr (p.mem_right n))) (p.labels_ne hne), scaleDiff, p.same]
  rfl

structure Paired (k : ℕ) (l h : Multiset RTree) (x y : Fin m → RTree) : Prop
    extends Listing (label k) l h x y where
  balanced : ∀ j, Moments.balanced (Moments.entry (counts x k) (counts x j) (counts y j))

theorem Paired.affine (p : Paired k l h x y) (j : ℕ) :
    ∃ A β γ : ℚ, (∀ i, counts x j i = A + β * counts x k i + γ * Moments.alpha (counts x k) i ∧
      counts y j i = A + β * counts x k i - γ * Moments.alpha (counts x k) i) ∧
      (γ ≠ 0 → ∃ Q : ℚ[X], Q.natDegree ≤ 2 ∧
        ∀ i, Q.eval (counts x k i) = (Moments.alpha (counts x k) i)^2) :=
  Moments.ratios p.counts_injective (p.balanced j)

theorem countpair_of_shared (q : M3.Pair a m s l h u v) (hmin : Least a k (l+h))
    (b : Book a m s k l h u v (labelCost a k) w ε η)
    (hc : ∃ x ∈ l, ∃ y ∈ h, label k x = label k y) :
    ∃ x y : Fin m → RTree, Paired k l h x y := by
  obtain ⟨z, hz, t, ht, he⟩ := hc
  obtain ⟨hl, hr⟩ := book_rows q b
  obtain ⟨hm, hn⟩ := hl.matching hr hmin.separated hz ht he hmin.varies
  obtain ⟨x, y, hp⟩ := aligned q.lenL hm hn
  exact ⟨x, y, hp, hp.ratios_balanced (by have := q.three; omega) hl hr hmin⟩

end StanleyM3.HighCol
