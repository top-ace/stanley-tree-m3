module
public import StanleyM3.HFT.StripIdentity
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

variable [IsAlgClosed E]

theorem scale_bound (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j))) :
    w (π (p j))^x.order < w (π x.U)^j :=
  lt_of_not_ge fun hg => no_whole d h hx ho hn (hasWhole_of_small d h hx ho hn hw hu hg)

theorem root_large (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j)))
    (ht : (x.D.map π).IsRoot t) : 1 < w t ∧ w (π (p j)) < w t^j := by
  have hs := short_of_max d.toSizes hx ho le_rfl
  have hg := scale_bound d h hx ho hn hw hu
  have hbig : 1 < w t := by
    by_contra! hb
    have hc : w (π x.U) ≤ w (π (p j))^k := by
      rw [gamma_root ht w,eval_eq_sum_range]
      apply w.map_sum_le
      intro i _
      obtain ⟨f,hf,he⟩ := width_core π hs (h.number _ hx ho) i
      rw [← he,map_mul,map_pow]
      apply (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hb)).trans
      by_cases hz : f = 0
      · rw [hz,map_zero,map_zero]; exact zero_le
      rw [hw.large hu hz]
      exact pow_le_pow_right₀ hu.le hf
    have hk := count_bound j x.children
    rw [h.number _ hx ho] at hk
    have he := order_node x.children
    rw [node_children] at he
    have hp := pow_le_pow_left₀ zero_le hc j
    rw [← pow_mul] at hp
    exact hg.not_ge (hp.trans (pow_le_pow_right₀ hu.le (by omega)))
  refine ⟨hbig,lt_of_not_ge fun he => ?_⟩
  obtain ⟨y,_,hy,hy'⟩ := natural_partner d h hx ho hn ht hw hu hbig he
  exact no_whole d h hx ho hn ⟨t,ht,y,hy,hy'⟩

theorem only_max (d : Data π r j l m) (h : Separated r j k l m)
    (hn : ∀ x : RTree, x.order = r → π x.U ≠ 0) (hx : x ∈ l+m) : x.order = r := by
  rcases d.split x hx with ⟨ho,_⟩|ho
  · exact ho
  obtain ⟨t,ht⟩ := root_exists π x
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  rcases d.split y hy with ⟨he,_⟩|he
  · obtain ⟨W,hw,hu⟩ := infinity (independent_variable d.ind d.pos d.lt)
    have hl := (root_large d h hy he (hn _ he) hw hu ht').1
    have htr : Transcendental (lower π (j-1)) t := fun ha => hl.not_ge (trivial_alg hw ha)
    exact (no_whole d h hy he (hn _ he) ⟨t,ht',x,(small_match d.lt ho htr ht).1,ht⟩).elim
  exact (hne (smaller_unique d.ind d.lt ho he ht ht')).elim

end StanleyM3.HFT.Low

namespace StanleyM3.HFT
open Low RTree Unused High WeightFace Polynomial
variable {r j k : ℕ} {l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E] {π : R →+* E}

/-- Exclusion of the natural scale at every place above u = infinity.
All trees have maximal order. The assertion is uniform over valuations. -/
theorem scale (d : Data π r j l m) (h : Separated r j k l m)
    (hn : ∀ x : RTree, x.order = r → π x.U ≠ 0) :
    (∀ x ∈ l+m, x.order = r ∧ count j x.children = k) ∧
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation E Γ),
      Place.Base (lower π (j-1)) w → 1 < w (π (p j)) →
      ∀ x ∈ l+m, w (π (p j))^r < w (π x.U)^j ∧
        ∀ t, (x.D.map π).IsRoot t → 1 < w t ∧ w (π (p j)) < w t^j := by
  have hall : ∀ x ∈ l+m, x.order = r := fun _ hx => only_max d h hn hx
  refine ⟨fun x hx => ⟨hall x hx,h.number _ hx (hall x hx)⟩,?_⟩
  intro Γ _ w hw hu x hx
  have ho := hall _ hx
  exact ⟨(ho ▸ scale_bound d h hx ho (hn _ ho) hw hu),
    fun _ ht => root_large d h hx ho (hn _ ho) hw hu ht⟩

end StanleyM3.HFT
