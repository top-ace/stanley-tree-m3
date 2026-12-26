module
public import StanleyM3.Three.Isotropic

/-! Instead of splitting a binary quadratic form, use the first
coefficient outside the isotropic line. The convolution at that index
plus each successive index forces the next coefficient into the plane. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {α : V} {U T : Seq}

theorem first_null (hr : r < n) (hn : 2*n ≤ k) (hs : Paired k U U)
    (hU : ∀ i < 2*n, U i ∈ perpendicular α) (hl : ∀ i < r, U i ∈ affineLine α) :
    form Fr 3 (U r) (U r) = 0 := by
  have he := hs (r+r) (by omega)
  rw [sum_eq_single_of_mem (r,r) (by simp)] at he
  · exact he
  rintro ⟨i,j⟩ h hne
  simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at h hne
  change form Fr 3 (U i) (U j) = 0
  by_cases hi : i < r
  · exact perp_pair (hl i hi) (hU j (by omega))
  rw [form_symm]
  exact perp_pair (hl j (by omega)) (hU i (by omega))

theorem next_null (ha : Nonconstant α) (hn : 2*n ≤ k) (hs : Paired k U U)
    (hU : ∀ i < 2*n, U i ∈ perpendicular α) (hl : ∀ i < r, U i ∈ affineLine α)
    (hh : U r ∉ affineLine α) (hv : Isotropic (affinePlane α (U r)))
    (hi : i < n) : U i ∈ affinePlane α (U r) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_trichotomy i r with h|h|h
    · exact line_plane _ _ (hl i h)
    · rw [h];exact second_plane _ _
    apply complete_plane ha hh hv (hU i (by omega))
    have he := hs (r+i) (by omega)
    rw [← add_sum_erase _ _ (show (r,i) ∈ antidiagonal (r+i) by simp),
      sum_eq_single_of_mem (i,r) (by simp [Nat.add_comm,h.ne'])] at he
    · change form Fr 3 (U r) (U i) + form Fr 3 (U i) (U r) = 0 at he
      rw [form_symm (U i),← two_mul] at he
      exact (mul_eq_zero.mp he).resolve_left two_ne_zero
    rintro ⟨j,t⟩ h₁ h₂
    simp only [mem_erase,mem_antidiagonal,ne_eq,Prod.mk.injEq] at h₁ h₂
    change form Fr 3 (U j) (U t) = 0
    by_cases hj : j < r
    · exact perp_pair (hl j hj) (hU t (by omega))
    by_cases ht : t < r
    · rw [form_symm]
      exact perp_pair (hl t ht) (hU j (by omega))
    exact hv _ (ih j (by omega) (by omega)) _ (ih t (by omega) (by omega))

theorem extra_null (hr : r < n) (hn : n ≤ k) (hs : Paired k U T)
    (hT : ∀ i < n, T i ∈ perpendicular α) (hl : ∀ i < r, U i ∈ affineLine α) :
    form Fr 3 (U r) (T 0) = 0 := by
  have he := hs r (by omega)
  rw [sum_eq_single_of_mem (r,0) (by simp)] at he
  · exact he
  rintro ⟨i,j⟩ h hne
  simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at h hne
  exact perp_pair (hl i (by omega)) (hT j (by omega))

theorem isotropic_cover (ha : Nonconstant α) (hp : 0 < n) (hn : 2*n ≤ k)
    (hs : Paired k U U) (ht : Paired k U T) (hv : Paired k T T)
    (hα : α ∈ perpendicular α) (hU : ∀ i < 2*n, U i ∈ perpendicular α)
    (hT : ∀ i < n, T i ∈ perpendicular α) :
    ∃ W, Isotropic W ∧ Contains W α U T n := by
  classical
  by_cases hl : ∀ i < n, U i ∈ affineLine α
  · exact ⟨affinePlane α (T 0),plane_iso hα (hT 0 hp) (paired_at hv (by omega)),
      base_plane _ _,first_plane _ _,second_plane _ _,fun i hi => line_plane _ _ (hl i hi)⟩
  push Not at hl
  let r := Nat.find hl
  obtain ⟨hr,hh⟩ := Nat.find_spec hl
  have h₀ (i) (hi : i < r) : U i ∈ affineLine α :=
    not_not.mp (fun he => Nat.find_min hl hi ⟨hi.trans hr,he⟩)
  have h₁ := first_null hr hn hs hU h₀
  have h₂ := plane_iso hα (hU r (by omega)) h₁
  exact ⟨affinePlane α (U r),h₂,base_plane _ _,first_plane _ _,
    complete_plane ha hh h₂ (hT 0 hp) (extra_null hr (by omega) ht hT h₀),
    fun _ hi => next_null ha hn hs hU h₀ hh h₂ hi⟩

end StanleyM3.Three

