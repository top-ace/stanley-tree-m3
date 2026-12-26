module
public import StanleyM3.Path.Induction
public import StanleyM3.Path.Variation
public import StanleyM3.Path.LastCut
public import StanleyM3.Path.Nest

/-! Entry points for the single-edge table, common positions, and the
comparison of two varying upper trees after their last common position. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree M3 HFT.High

variable {t : Multiset RTree} {x y : RTree} {a i j k : ℕ}

/-- The table hypothesis of the common positions corollary. -/
def Table (t : Multiset RTree) (a : ℕ) : Prop :=
  ∀ j, 0 < j → j < a → Common t (fun x => number x j)

theorem number_at_zero (x : RTree) : number x 0 = 0 := by
  by_contra! h
  obtain ⟨y, _, he⟩ := number_pos.mp (Nat.pos_of_ne_zero h)
  exact y.order_pos.ne' he

theorem Table.linear (h : Table t a) (hk : k < a) :
    Common t (fun x => (layer x.P k).coeff (Finsupp.single k 1)) := by
  intro x hx y hy
  apply common_layer_number
  by_cases h0 : k = 0
  · rw [h0, number_at_zero, number_at_zero]
  exact h _ (Nat.pos_of_ne_zero h0) hk x hx y hy

theorem Table.present (h : Table t a) (ha : ∀ z ∈ t, z.order = a)
    (hj : 2*j < a) : Common t (fun x => Present x j) := by
  intro x hx y hy
  have hn (k : ℕ) (hk : 0 < k) (hl : k < x.order) :=
    h k hk (hl.trans_eq (ha x hx)) x hx y hy
  exact propext ((positions ((ha x hx).trans (ha y hy).symm) hn).1 j
    (hj.trans_eq (ha x hx).symm))

theorem Table.consecutive (h : Table t a) (ha : ∀ z ∈ t, z.order = a)
    (hj : 2*j < a) (hx : x ∈ t) (hy : y ∈ t) (hc : Consecutive x i j) :
    Consecutive y i j := by
  obtain ⟨hi, hp, hij, hn⟩ := hc
  have he (d : ℕ) (hd : d ≤ j) : Present x d = Present y d :=
    h.present ha (by omega) x hx y hy
  exact ⟨he _ hij.le ▸ hi, he _ le_rfl ▸ hp, hij,
    fun d hd hd' => he _ hd'.le ▸ hn d hd hd'⟩

/-- Joint form of (correctpath) and (segfirst). It records the actual
segments, the leading difference before specialization, and a nonzero
specialized difference below the final possible layer. -/
theorem path (hp : SameThrough x y i) (hx : Consecutive x i j)
    (hy : Consecutive y i j) (hb : 2*j ≤ x.order) (hne : upper x j ≠ upper y j) :
    ∃ v w : RTree, v.order = j-i ∧ w.order = j-i ∧ v ≠ w ∧
      lower x i = link v (lower x j) ∧ lower y i = link w (lower y j) ∧
      product x i = product y i ∧ layer (product x i) 0 = 1 ∧
      Agree (j-i) (upper x j).P (product x i * v.P) ∧
      Agree (j-i) (upper y j).P (product x i * w.P) ∧
      (upper x j).P = returnMap (route x i) (j-i) v.P ∧
      (upper y j).P = returnMap (route x i) (j-i) w.P ∧
      (∃ k, 0 < k ∧ k < j-i ∧ Starts k (v.P-w.P) ∧
        Starts k ((upper x j).P-(upper y j).P) ∧
        layer ((upper x j).P-(upper y j).P) k = layer (v.P-w.P) k) ∧
      (∃ k, 0 < k ∧ k + 2 ≤ j-i ∧
        (∀ d < k, barR (layer ((upper x j).P-(upper y j).P) d) = 0) ∧
        barR (layer ((upper x j).P-(upper y j).P) k) ≠ 0) := by
  obtain ⟨v, w, hv, hw, hn, h1, h2, h3, h4⟩ := changing_segment hp hx hy hb hne
  have hij := hx.2.2.1
  refine ⟨v, w, hv, hw, hn, h3, h4, hp.product_eq le_rfl (by omega), product_zero .., ?_⟩
  rw [h1, h2]
  refine ⟨hv ▸ truncate_path _ _, hw ▸ truncate_path _ _, ?_, ?_, ?_, ?_⟩
  · rw [← hv, return_P]
  · rw [← hw, return_P]
  · rw [← hv]
    exact first_variation _ (hv.trans hw.symm) hn
  · obtain ⟨k, hk, hk', h0, hne', he⟩ := geometric_variation (route x i) (hv.trans hw.symm) hn
    exact ⟨k, hk, hk'.trans_eq hv, fun d hd => (h0 d hd).2, he.trans_ne hne'⟩

end StanleyM3.Path
