module
public import StanleyM3.M3.Comparison

/-! ## Examples with prescribed maximal split size and multiplicity

Attach any multiset of at least two rooted trees of equal order to a
new vertex, along with any smaller rooted trees. All maximum splits
come from the prescribed large branches. This also gives finite models
for every pair of positive size and multiplicity at least three. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Centroid
open SimpleGraph Cuts Finset RTree
open scoped Classical

variable {V : Type} [Fintype V] {F : SimpleGraph V} {u v : V} {x : RTree}
variable {d t : ℕ} {l h : Multiset RTree}

/-- An incident edge supplies a positive summand at the corresponding
one-part rooted coefficient, even before a centroid is known. -/
theorem branch_order_mem (hx : Represents F u x) (hu : F.Adj u v) :
    (branch F u v).card ∈ (descendants x).map order := by
  have hF := hx.agrees.1
  rw [← Multiset.count_pos, ← Nat.cast_pos (α := ℚ), ← coeff_P, ← hx.agrees.2.2.1,
    cutP, MvPolynomial.coeff_sum]
  refine sum_pos' ?_ ⟨{s(u,v)}, mem_powerset.mpr
    (singleton_subset_iff.mpr (mem_edgeFinset.mpr (F.mem_edgeSet.mpr hu))), ?_⟩
  · intro S _
    rw [mon_as_monomial, MvPolynomial.coeff_monomial]
    split <;> simp
  rw [Finset.coe_singleton, others_single hF hu (base_notMem hF hu)]
  simp [mon, p]

theorem descendant_bound (hd : ∀ z ∈ x.children, z.order ≤ d) :
    ∀ z ∈ descendants x, z.order ≤ d := by
  rw [descendants_eq]
  intro z hz
  rcases Multiset.mem_add.mp hz with h|h
  · exact hd _ h
  obtain ⟨w,hw,hz⟩ := Multiset.mem_bind.mp h
  exact (descendant_lt hz).le.trans (hd _ hw)

/-- No restriction on the shapes or repetitions in either multiset. -/
theorem graft_parameters (hF : Represents F u (node (l+h))) (ht : 2 ≤ l.card)
    (hl : ∀ z ∈ l, z.order = d) (hh : ∀ z ∈ h, z.order < d) :
    IsCentroid F u ∧ a F = d ∧ m F = l.card := by
  have hb : ∀ z ∈ (node (l+h)).children, z.order ≤ d := by
    rw [children_node]
    exact fun z hz => (Multiset.mem_add.mp hz).elim
      (fun hz => (hl _ hz).le) (fun hz => (hh _ hz).le)
  have hc : IsCentroid F u := by
    intro v hv
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp (branch_order_mem hF hv)
    have := descendant_bound hb z hz
    have := Nat.mul_le_mul_right d ht
    rw [hF.agrees.2.1,order_node,M3.total_add,M3.total_equal hl]
    omega
  have hs := descendants_splits hc hF
  have ha : a F = d := by
    apply le_antisymm
    · apply Multiset.sup_le.mpr
      rw [← hs]
      intro n hn
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hn
      exact descendant_bound hb z hz
    obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < l.card by omega)
    rw [← hl z hz]
    exact order_le hs (child_mem (by rw [children_node]; exact Multiset.mem_add.mpr (.inl hz)))
  refine ⟨hc,ha,?_⟩
  rw [← child_count hs,ha,children_node,Multiset.filter_add,Multiset.filter_eq_self.mpr hl,
    Multiset.filter_eq_nil.mpr (fun z hz => (hh z hz).ne),add_zero]

/-- The size constraint coming from the centroid, including the
exceptional case in which every branch has order one. -/
theorem parameter_bounds (hF : F.IsTree) (ht : 3 ≤ m F) :
    0 < a F ∧ m F * a F < Fintype.card V ∧
      (a F = 1 → Fintype.card V = m F + 1) := by
  obtain ⟨u,hu⟩ := exists_centroid hF
  obtain ⟨x,hx⟩ := from_graph F u hF
  obtain ⟨l,h,hc,hl,h₁,h₂,_⟩ := M3.split_lists (centroid_bounds hu hx)
  have hn : Fintype.card V = m F * a F + total h + 1 := by
    have hnode : x = node (l+h) := by rw [← hc,node_children]
    rw [hx.agrees.2.1,hnode,order_node,M3.total_add,M3.total_equal h₁,hl]
  refine ⟨a_pos hF ht,by omega,fun he => ?_⟩
  have hh : h = 0 := Multiset.eq_zero_of_forall_notMem fun z hz => by
    have := h₂ z hz
    have := order_pos z
    omega
  simpa [hh,he,total] using hn

/-- An explicit tree on Fin n for every feasible triple. -/
theorem realize_parameters {n : ℕ} (hd : 0 < d) (ht : 2 ≤ t) (hn : t*d < n)
    (h₁ : d = 1 → n = t+1) :
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ a G = d ∧ m G = t := by
  let z := node 0
  have hz : z.order = 1 := by simp [z,order_node,total]
  have copies (j : ℕ) (y : RTree) : ∀ w ∈ Multiset.replicate j y, w.order = y.order :=
    fun _ hw => congrArg order (Multiset.mem_replicate.mp hw).2
  let x := node (Multiset.replicate (d-1) z)
  have hx : x.order = d := by
    unfold x
    rw [order_node,M3.total_equal (copies _ _),Multiset.card_replicate,hz]
    omega
  let big := Multiset.replicate t x
  let little := Multiset.replicate (n-(t*d+1)) z
  have hl : ∀ w ∈ big, w.order = d := fun _ hw => (copies _ _ _ hw).trans hx
  have hs : ∀ w ∈ little, w.order < d := by
    intro w hw
    obtain ⟨hk,rfl⟩ := Multiset.mem_replicate.mp hw
    by_cases h : d = 1
    · have := h₁ h
      rw [h,mul_one] at hk
      omega
    omega
  have he : (node (big+little)).order = n := by
    rw [order_node,M3.total_add,M3.total_equal hl,M3.total_equal (copies _ _),
      Multiset.card_replicate,Multiset.card_replicate,hz]
    omega
  obtain ⟨H,hH⟩ := exists_model (node (big+little))
  let f := Fintype.equivFinOfCardEq (hH.sizes.1.trans he)
  let G := (whole H).map f
  let g : whole H ≃g G := Iso.map f (whole H)
  have hG : Represents G (g H.root) (node (big+little)) := ⟨H,hH,g,rfl⟩
  have hb : big.card = t := Multiset.card_replicate ..
  obtain ⟨_,ha,hm⟩ := graft_parameters hG (ht.trans_eq hb.symm) hl hs
  exact ⟨G,hG.agrees.1,ha,hm.trans hb⟩

theorem feasible_iff {n : ℕ} (ht : 3 ≤ t) :
    (∃ G : SimpleGraph (Fin n), G.IsTree ∧ a G = d ∧ m G = t) ↔
      0 < d ∧ t*d < n ∧ (d = 1 → n = t+1) := by
  refine ⟨?_, fun h => realize_parameters h.1 (by omega) h.2.1 h.2.2⟩
  rintro ⟨G,hG,rfl,rfl⟩
  simpa only [Fintype.card_fin] using parameter_bounds hG ht

/-- In particular the smallest possible order is attained for every
positive d and every t ≥ 3. Taking d = t+1 gives examples strictly
beyond the elementary range in which the multiplicity bounds the size. -/
theorem realize_minimum (hd : 0 < d) (ht : 3 ≤ t) :
    ∃ G : SimpleGraph (Fin (t*d+1)), G.IsTree ∧ a G = d ∧ m G = t :=
  (feasible_iff ht).mpr ⟨hd, Nat.lt_succ_self _, fun he => by rw [he,mul_one]⟩

end StanleyM3.Centroid
