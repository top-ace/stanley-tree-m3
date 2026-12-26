module
public import StanleyM3.Cross.Probe

/-! Choosing three distinct indices with their closest pair first. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

structure Order3 (a b c : Fin 3) : Prop where
  ab : a≠b
  ac : a≠c
  bc : b≠c

theorem Order3.swap (h : Order3 a b c) : Order3 b a c := ⟨h.ab.symm,h.bc,h.ac⟩
theorem Order3.turn (h : Order3 a b c) : Order3 b c a := ⟨h.bc,h.ab.symm,h.ac.symm⟩

theorem Order3.all (h : Order3 a b c) : (univ : Finset (Fin 3)) = {a,b,c} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [h.ab,h.ac,h.bc]

theorem Order3.or (h : Order3 a b c) (i : Fin 3) : i=a ∨ i=b ∨ i=c := by
  have he := mem_univ i
  rwa [h.all,mem_insert,mem_insert,mem_singleton] at he

theorem Order3.sum {T : Type} [AddCommMonoid T] (h : Order3 a b c) (f : Fin 3 → T) :
    (∑ i,f i)=f a+f b+f c := by rw [h.all];simp [h.ab,h.ac,h.bc,add_assoc]

theorem Order3.center (h : Order3 a b c) (F Y : TripleSeries) :
    dot3 F Y=(∑ i,F i)*Y a + (F b*(Y b-Y a) + F c*(Y c-Y a)) := by
  rw [dot3,h.sum,h.sum];ring

theorem Hit.sub_high (h : Hit n (A-B)) (he : Close (n+1) A C') : Hit n (C'-B) :=
  h.congr (he.sub (Close.refl ..))

structure Spacing (Y : TripleSeries) (u r : ℕ) (a b c : Fin 3) : Prop extends Order3 a b c where
  sorted : u≤r
  branch : Hit r (Y b-Y a)
  far : Hit u (Y c-Y a)
  far' : Hit u (Y c-Y b)

theorem Spacing.swap (h : Spacing Y u r a b c) : Spacing Y u r b a c :=
  ⟨h.toOrder3.swap,h.sorted,h.branch.swap,h.far',h.far⟩

theorem Spacing.common (h : Spacing Y u r a b c) (i j : Fin 3) : Close u (Y i) (Y j) := by
  have h₁ (i) : Close u (Y i) (Y a) := by
    rcases h.or i with rfl|rfl|rfl
    · exact Close.refl ..
    · exact mono_dvd h.branch.1 h.sorted
    exact h.far.1
  exact (h₁ i).trans (h₁ j).symm

theorem Spacing.transfer (h : Spacing Y u r a b c) (hc : ∀ i,Close d (Y i) (Z i))
    (hr : r<d) : Spacing Z u r a b c :=
  ⟨h.toOrder3,h.sorted,h.branch.congr (((hc _).sub (hc _)).mono hr),
    h.far.congr (((hc _).sub (hc _)).mono (h.sorted.trans_lt hr)),
    h.far'.congr (((hc _).sub (hc _)).mono (h.sorted.trans_lt hr))⟩

theorem Spacing.mult (h : Spacing Y u r a b c) (hs : A.coeff 0=1) :
    Spacing (fun i => A*Y i) u r a b c := by
  refine ⟨h.toOrder3,h.sorted,?_,?_,?_⟩ <;> rw [← mul_sub]
  · simpa only [zero_add] using (Hit.unit hs).mul h.branch
  · simpa only [zero_add] using (Hit.unit hs).mul h.far
  simpa only [zero_add] using (Hit.unit hs).mul h.far'

theorem spacing_of_max (ho : Order3 a b c) (ha : Hit r (Y b-Y a))
    (hb : Hit u (Y c-Y a)) (hc : Hit t (Y c-Y b)) (hu : u≤r) (ht : t≤r) :
    Spacing Y u r a b c := by
  refine ⟨ho,hu,ha,hb,?_⟩
  rcases hu.eq_or_lt with he|he
  · have h₀ : Close u (Y c) (Y b) :=
      (show Close u (Y c) (Y a) from hb.1).trans (by rw [he];exact ha.swap.1)
    rwa [show u=t from le_antisymm (hc.bounds h₀) (ht.trans_eq he.symm)]
  exact (hb.swap.sub_high (show Close (u+1) (Y a) (Y b) from mono_dvd ha.swap.1 he)).swap

theorem spacing_exists (h : ∀ i j : Fin 3,i≠j→Y i ≠ Y j) :
    ∃ u r a b c,Spacing Y u r a b c := by
  let S := univ.filter fun z : Fin 3 × Fin 3 => z.1≠z.2
  have hs : S.Nonempty := ⟨(0,1),by simp [S]⟩
  obtain ⟨⟨a,b⟩,hab,hm⟩ := exists_max_image S
    (fun z => (Y z.2-Y z.1).natTrailingDegree) hs
  have he : a≠b := (mem_filter.mp hab).2
  obtain ⟨c,hc,hc'⟩ := third_index (by decide : 3≤3) he
  exact ⟨_,_,a,b,c,spacing_of_max ⟨he,hc.symm,hc'.symm⟩
    (hit_exists (sub_ne_zero.mpr (h _ _ he.symm))) (hit_exists (sub_ne_zero.mpr (h _ _ hc)))
    (hit_exists (sub_ne_zero.mpr (h _ _ hc'))) (hm (a,c) (by simp [S,hc.symm]))
      (hm (b,c) (by simp [S,hc'.symm]))⟩

end StanleyM3.Cross
