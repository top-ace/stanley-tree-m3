module
public import StanleyM3.Disjoint.Peaks

/-! Each line through distinct matched nodes contributes at least
the total number of its entries minus one to the leading product. -/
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

theorem endpoint (hd : d ≠ 0) (hne : A i ≠ A j) (he : det d (A j-A i)=0) :
    ∃ x, ∃ I : Finset (Fin m), (∀ k, k ∈ I ↔ A k=x) ∧
      I ⊆ fiber A (A i) d ∧ 0 < I.card ∧ (fiber A (A i) d \ I).Nonempty ∧
      ∀ k ∈ fiber A (A i) d \ I, det d (A k-x)=0 ∧ 0 < dot d (A k-x) := by
  let T := fiber A (A i) d
  have hi : i ∈ T := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hj : j ∈ T := mem_filter.mpr ⟨mem_univ _,by rwa [det_sub,sub_eq_zero] at he⟩
  obtain ⟨k,hk,hmin⟩ := exists_min_image T (fun k => dot d (A k)) ⟨i,hi⟩
  let I := univ.filter (fun u => A u = A k)
  have hh (u) : u ∈ I ↔ A u=A k := by simp [I]
  refine ⟨A k,I,hh,?_,card_pos.mpr ⟨k,(hh k).mpr rfl⟩,?_,?_⟩
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _,((congrArg _ ((hh _).mp hs)).trans (mem_filter.mp hk).2)⟩
  · by_cases hv : A i = A k
    · exact ⟨j,mem_sdiff.mpr ⟨hj,fun h => hne (hv.trans ((hh _).mp h).symm)⟩⟩
    exact ⟨i,mem_sdiff.mpr ⟨hi,mt (hh _).mp hv⟩⟩
  intro u hu
  have hv := (mem_sdiff.mp hu).1
  have hw := (mem_filter.mp hv).2.trans (mem_filter.mp hk).2.symm
  rw [det_sub,dot_sub,sub_eq_zero]
  exact ⟨hw,sub_pos.mpr ((hmin _ hv).lt_of_ne
    (fun h => (mem_sdiff.mp hu).2 ((hh _).mpr (axes hd hw h.symm))))⟩

theorem line_fact {T I : Finset (Fin m)} (hi : I ⊆ T)
    {f : Fin m → ℚ[X]} (he : ∀ j ∈ T \ I, det d (A j-x) = 0)
    (hf : ∀ j, f j = proj d (x-A j)) :
    ∏ j ∈ univ \ I, (X-C (f j)) =
      (∏ j ∈ univ \ T, (X-C (f j))) *
      ∏ j ∈ T \ I, alongLine (fun i => dot d (A i-x)) j := by
  have hh : T \ I ⊆ univ \ I := by
    intro j hj
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hj).2⟩
  have hs : (univ \ I) \ (T \ I) = univ \ T := by
    ext i
    simp only [mem_sdiff,mem_univ,true_and]
    exact ⟨fun h ht => h.2 ⟨ht,h.1⟩,fun h => ⟨mt (@hi i) h,fun ht => h ht.1⟩⟩
  rw [← prod_sdiff hh,hs]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [hf,show x - A i = -(A i-x) from (neg_sub ..).symm,proj_neg,proj,he i hi,map_zero,zero_add,map_neg,alongLine]
  ring

namespace Frame
variable (g : Frame m N l A₀ B₀ δ)
include g

theorem pole (hmatch : ground B₀ = ground A₀) : Pole (ground A₀) (diff A₀ B₀ δ) := by
  intro d hd i j hne he
  obtain ⟨x,I,hI,hsub,hpos,hne',hmin⟩ := endpoint hd hne he
  let f := view x d ∘ A₀
  let g' := view x d ∘ B₀
  have hf (j) : (f j).coeff 0 = proj d (x-ground A₀ j) := view_zero ..
  have hg (j) (hj : j ∈ I) : (g' j).coeff 0=0 := by
    rw [show (g' j).coeff 0 = proj d (x-ground B₀ j) from view_zero ..,hmatch,
      (hI j).mp hj,sub_self,proj_zero]
  have hn (j) (hj : j ∉ I) : (f j).coeff 0 ≠ 0 := by
    rw [hf]
    exact proj_ne hd (sub_ne_zero.mpr (fun h => hj ((hI j).mpr h.symm)))
  have hp := g.peak_row x hd i
  rw [g.row_sum i] at hp
  obtain ⟨H,hH⟩ := block_reduced (f := f) (g := g') (g.power.projection x d) g.budget
    hp.dvd hpos hg hn
  rw [line_fact hsub (fun j hj => (hmin _ hj).1) hf,← mul_assoc] at hH
  have hh := line_divides (fun j hj => (hmin j hj).2) hne' hpos hH
  rw [hp.coeff,dvd_neg,card_sdiff_add_card_eq_card hsub] at hh
  have hl : (fiber (ground A₀) (ground A₀ i) d).card-1 ≤
      (∏ j, proj d (diff A₀ B₀ δ i j)).natTrailingDegree := by
    apply le_of_not_gt
    intro h
    exact trailingCoeff_ne_zero.mpr hp.ne (X_pow_dvd_iff.mp hh _ h)
  rw [order_count hd (g.nonzero i)] at hl
  omega

end Frame
end StanleyM3.Disjoint.Plot
