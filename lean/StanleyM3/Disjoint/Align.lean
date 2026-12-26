module
public import StanleyM3.Disjoint.PoleOrder

/-! Matching residue rows. The equal residue lists are reindexed
before any simplicity assumption. The multiplicity bound is then
applied to an arbitrary such indexing. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
open Polynomial
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}

theorem perm_of_lists {K : Type} {x y : Fin m → K} (h : univ.val.map x = univ.val.map y) :
    ∃ p : Equiv.Perm (Fin m), y ∘ p = x := by
  have he (c : K) : Fintype.card {i // x i = c} = Fintype.card {i // y i = c} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have ht := congrArg (Multiset.count c) h
    rw [Multiset.count_map,Multiset.count_map] at ht
    simpa only [← Finset.filter_val, Finset.card_val,eq_comm] using ht
  let e (c : K) := Fintype.equivOfCardEq (he c)
  let p := (Equiv.sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv y))
  exact ⟨p,funext fun i => (e (x i) ⟨i,rfl⟩).property⟩

theorem perm_of_roots {K : Type} [CommRing K] [IsDomain K] {x y : Fin m → K}
    (h : ∏ i, (X-C (x i)) = ∏ i, (X-C (y i))) :
    ∃ p : Equiv.Perm (Fin m), y ∘ p = x := by
  apply perm_of_lists
  rw [← roots_multiset_prod_X_sub_C (univ.val.map x),← roots_multiset_prod_X_sub_C (univ.val.map y),
    Multiset.map_map,Multiset.map_map]
  exact congrArg roots h

namespace Frame
variable (g : Frame m N l A₀ B₀ δ)
include g

theorem align (hl : 0 < l) : ∃ p : Equiv.Perm (Fin m), ground (B₀ ∘ p) = ground A₀ := by
  let d : V := (1,0)
  have hd : d ≠ 0 := by simp [d]
  obtain ⟨i,hi⟩ := g.total
  have he := slice_positive (g.power.projection 0 d) i (hl.trans g.budget)
  rw [(g.peak_row 0 hd i).low (show 0 < _ by rwa [hi]),neg_zero,map_zero,slice_sub,
    slice_block,slice_block,sub_eq_zero] at he
  obtain ⟨p,hp⟩ := perm_of_roots he
  refine ⟨p,funext fun j => ?_⟩
  have hh := congrFun hp j
  simp only [Function.comp_apply,view_zero,zero_sub] at hh
  exact neg_injective (proj_injective hd hh)

theorem perm (p : Equiv.Perm (Fin m)) :
    Frame m N l A₀ (B₀ ∘ p) (fun i j => δ i (p j)) := by
  refine ⟨g.size,?_,fun i j => g.hit i (p j),g.budget,?_,?_,?_⟩
  · intro d hd c ha hb
    apply g.wide d hd c ha
    intro i
    obtain ⟨j,rfl⟩ := p.surjective i
    exact hb j
  · obtain ⟨i,hi⟩ := g.total
    exact ⟨i,(Equiv.sum_comp p (δ i)).trans hi⟩
  · intro L j hj
    have hp := g.power L j hj
    change Close _ _ (∑ i, (axisEval L (B₀ (p i)))^j)
    rwa [Equiv.sum_comp p (fun i => (axisEval L (B₀ i))^j)]
  intro s hs
  change Close _ _ (∑ i, prodForm s (B₀ (p i)))
  rw [Equiv.sum_comp p (fun i => prodForm s (B₀ i))]
  exact g.test s hs

theorem separate (hl : l = 0) : Separate (ground A₀) (ground B₀) := by
  intro i j
  have he := g.row_sum i
  rw [hl,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at he
  exact (g.hit i j).zero.mp (he _ (mem_univ _))

theorem matched (he : ground B₀ = ground A₀) :
    Function.Injective (ground A₀) ∧ Clean (diff A₀ B₀ δ) ∧
      (∀ i j, i ≠ j → ground A₀ i ≠ ground B₀ j) := by
  have h := g.deck
  rw [he] at h
  have hi := matched_injective h (g.pole he)
  exact ⟨hi,matched_clean h hi,fun i j hij => by rw [he];exact hi.ne hij⟩

theorem diagonal (ho : ∀ i j, i ≠ j → ground A₀ i ≠ ground B₀ j) (i : Fin m) :
    δ i i = l := by
  rw [← g.row_sum i,sum_eq_single_of_mem i (mem_univ _)
    (fun j _ hji => (g.hit i j).zero.mpr (ho _ _ hji.symm))]

end Frame
end StanleyM3.Disjoint.Plot
