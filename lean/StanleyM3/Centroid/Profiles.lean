module
public import StanleyM3.Centroid.Center
public import StanleyM3.NW.Components
public import Mathlib.Data.Finsupp.Weight

/-! The two-factor coefficients of the unrooted cut polynomial record the
single-edge split multiset. At a centroid the same counts occur as the
linear coefficients after omitting the root component. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Centroid
open SimpleGraph Cuts Finset MvPolynomial
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] {F : SimpleGraph V} {G : SimpleGraph W}
variable {u x y : V} {S : Finset (Sym2 V)}

theorem card_blocks_cut (hF : F.IsTree) (hS : S ⊆ F.edgeFinset) :
    (blocks (F.deleteEdges ↑S)).card = S.card + 1 := by
  have he := NW.card_edges_add_card_blocks (hF.isAcyclic.anti (deleteEdges_le ↑S))
  rw [edgeFinset_deleteEdges, card_sdiff_of_subset hS] at he
  have := hF.card_edgeFinset
  have := card_le_card hS
  omega

theorem card_others_cut (hF : F.IsTree) (hS : S ⊆ F.edgeFinset) (u : V) :
    (others (F.deleteEdges ↑S) u).card = S.card := by
  rw [others, card_erase_of_mem (block_mem ..), card_blocks_cut hF hS, Nat.add_sub_cancel]

omit [Fintype V] in
theorem mon_as_monomial (t : Finset (Finset V)) :
    mon t = monomial (∑ d ∈ t, Finsupp.single d.card 1) 1 := by
  rw [monomial_sum_one]
  rfl

omit [Fintype V] in
theorem coeff_mon_zero (t : Finset (Finset V)) (d : ℕ →₀ ℕ) (h : t.card ≠ d.degree) :
    (mon t).coeff d = 0 := by
  rw [mon_as_monomial, coeff_monomial]
  apply ite_eq_right
  intro he
  have := congrArg Finsupp.degree he
  exact h (by simpa [Finsupp.degree_single] using this)

theorem sum_singletons {α : Type} (E : Finset α) (f : Finset α → ℚ)
    (hz : ∀ A ⊆ E, A.card ≠ 1 → f A = 0) :
    ∑ A ∈ E.powerset, f A = ∑ e ∈ E, f {e} := by
  calc
    _ = ∑ A ∈ E.powerset.filter (fun A => A.card = 1), f A := by
      symm
      exact sum_subset (filter_subset ..) fun A hA h =>
        hz A (mem_powerset.mp hA) fun hc => h (mem_filter.mpr ⟨hA, hc⟩)
    _ = _ := by
      symm
      refine sum_bij (fun e _ => {e}) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro e he
        simp [he]
      · intro e _ e' _ h
        simpa using h
      intro A hA
      obtain ⟨hs, hc⟩ := mem_filter.mp hA
      obtain ⟨e, rfl⟩ := card_eq_one.mp hc
      exact ⟨e, singleton_subset_iff.mp (mem_powerset.mp hs), rfl⟩

theorem pair_eq {r s j n : ℕ} (h : r + s = n) (hj : 2 * j ≤ n) :
    Finsupp.single r 1 + Finsupp.single s 1 =
      (Finsupp.single j 1 + Finsupp.single (n - j) 1 : ℕ →₀ ℕ) ↔ j = min r s := by
  constructor
  · intro he
    have hv := Finsupp.ext_iff.mp he j
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hv
    split_ifs at hv <;> omega
  intro he
  rcases le_total r s with h' | h'
  · rw [min_eq_left h'] at he
    rw [he, show n - r = s by omega]
  rw [min_eq_right h'] at he
  rw [he, show n - s = r by omega, add_comm]

theorem coeff_single_cut {e : Sym2 V} (hF : F.IsTree) (he : e ∈ F.edgeSet)
    {j : ℕ} (hj : 2 * j ≤ Fintype.card V) :
    (mon (blocks (F.deleteEdges {e}))).coeff
      (Finsupp.single j 1 + Finsupp.single (Fintype.card V - j) 1) =
      if j = split F e then 1 else 0 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy := F.mem_edgeSet.mp he
    rw [blocks_pair hF hxy, mon_as_monomial,
      sum_insert (by simpa using branches_ne hF hxy), sum_singleton, coeff_monomial]
    exact if_congr (pair_eq (branch_add hF hxy) hj) rfl rfl

/-- Includes a possible bisection, whose coefficient counts the edge once. -/
theorem coeff_cutU_pair (hF : F.IsTree) {j : ℕ} (hj : 2 * j ≤ Fintype.card V) :
    (cutU F).coeff (Finsupp.single j 1 + Finsupp.single (Fintype.card V - j) 1) =
      ((splits F).count j : ℚ) := by
  rw [cutU, MvPolynomial.coeff_sum, sum_singletons, count_splits, ← sum_boole]
  · refine sum_congr rfl fun e he => ?_
    rw [Finset.coe_singleton]
    exact coeff_single_cut hF (mem_edgeFinset.mp he) hj
  intro A hA h
  apply coeff_mon_zero
  rw [card_blocks_cut hF hA, map_add, Finsupp.degree_single, Finsupp.degree_single]
  omega

theorem twice_le_of_mem (hF : F.IsTree) {j : ℕ} (hj : j ∈ splits F) :
    2 * j ≤ Fintype.card V := by
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hj
  have he' := mem_edgeFinset.mp (show e ∈ F.edgeFinset from he)
  induction e using Sym2.inductionOn with
  | _ x y =>
    have := branch_add hF (F.mem_edgeSet.mp he')
    rw [split_mk]
    omega

theorem card_eq (_hF : F.IsTree) (_hG : G.IsTree) (h : cutU F = cutU G) :
    Fintype.card V = Fintype.card W := NW.card_eq_of_cutU_eq h

theorem splits_eq (hF : F.IsTree) (hG : G.IsTree) (h : cutU F = cutU G) :
    splits F = splits G := by
  have hn := card_eq hF hG h
  apply Multiset.ext.mpr
  intro j
  by_cases hj : 2 * j ≤ Fintype.card V
  · have hj' := hj.trans_eq hn
    apply Nat.cast_injective (R := ℚ)
    rw [← coeff_cutU_pair hF hj, ← coeff_cutU_pair hG hj', h, hn]
  have hj' : ¬ 2 * j ≤ Fintype.card W := by omega
  exact (Multiset.count_eq_zero.mpr (mt (twice_le_of_mem hF) hj)).trans
    (Multiset.count_eq_zero.mpr (mt (twice_le_of_mem hG) hj')).symm

theorem coeff_cutP_centroid (hF : F.IsTree) (ho : IsCentroid F u) (j : ℕ) :
    (cutP F u).coeff (Finsupp.single j 1) = ((splits F).count j : ℚ) := by
  rw [cutP, MvPolynomial.coeff_sum, sum_singletons, count_splits, ← sum_boole]
  · refine sum_congr rfl fun e he => ?_
    obtain ⟨x, y, hxy, rfl, hu⟩ := orient hF u (mem_edgeFinset.mp he)
    rw [Finset.coe_singleton, others_single hF hxy hu, outward_split hF ho hxy hu]
    simp [mon, p, eq_comm]
  intro A hA h
  apply coeff_mon_zero
  rw [card_others_cut hF hA, Finsupp.degree_single]
  exact h

end StanleyM3.Centroid
