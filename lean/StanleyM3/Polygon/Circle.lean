module
public import StanleyM3.Polygon.Cycle

/-! Circular indices. A reflection from the first set to the second
chooses the reversed circular order on the other orbit. Any two
reflections differ by a motion, determined by one noncentral point. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m} {a b c t : ℚ}
variable {L M N : V →ₗ[ℚ] V}
variable {s : Shape} {π ρ : Fin s.size ≃ Fin m}

def Indexed {K : Type*} [Field K] (s : Shape) (D : Fin m → Fin m → K × K)
    (π ρ : Fin s.size ≃ Fin m) : Prop :=
  ∀ i j k l, area (D (π i) (ρ j)) (D (π k) (ρ l)) = 0 ↔ i+j = k+l

theorem fixed (g : Orbit A B) (h : Motion A B L) (he : L (A i) = A i) :
    ∀ x, L x = x := by
  apply h.fixed g.wide
  apply mul_right_cancel₀ (bil_pos g.wide (g.nz i)).ne'
  rw [← h.pair,he]

theorem reflect_order (g : Config A B D a) (h : Reflection A B d L)
    (π : Fin s.size ≃ Fin m) :
    ∃ ρ : Fin s.size ≃ Fin m, ∀ j, normed B (ρ j) = L (normed A (π (-j))) := by
  choose q hq using fun j => h.to_other (π (-j))
  have hi : Function.Injective q := by
    intro u v he
    exact neg_injective (π.injective (normed_inj g.left_injective
      (h.invol.injective ((hq u).trans (by rw [he,← hq])))))
  have hs : Function.Surjective q := by
    intro k
    obtain ⟨i,hi⟩ := h.from_other k
    refine ⟨-π.symm i,normed_inj g.right_injective ?_⟩
    rw [← hq,neg_neg,Equiv.apply_symm_apply,← hi,h.invol]
  exact ⟨Equiv.ofBijective q ⟨hi,hs⟩,fun _ => (hq _).symm⟩

theorem reflect_affine (g : Round s (normed A) (normed B) π)
    (h : Reflection A B d L)
    (hq : ∀ j, normed B (ρ j) = L (normed A (π (-j)))) :
    ∃ x y, det x y ≠ 0 ∧ ∀ i, normed B (ρ i) = s.vertex x y i := by
  obtain ⟨x,y,hd,hp⟩ := g.form
  refine ⟨L x,L (s.previous x y),?_,?_⟩
  · rw [h.det_neg,neg_ne_zero]
    cases s <;> simp [Shape.previous,hd]
  intro i
  rw [hq,hp,← s.backward]
  exact s.hom L.toAddMonoidHom _ _ _

theorem reflect_indexed (g : Config A B D a) (f : Round s (normed A) (normed B) π)
    (h : Reflection A B d L)
    (hq : ∀ j, normed B (ρ j) = L (normed A (π (-j)))) :
    Indexed s D π ρ := by
  intro i j k l
  obtain ⟨T,hT,ht⟩ := g.mirror (π i) (ρ j)
  have hs := ht _ _ (det_self _)
  obtain ⟨R,hR,hr⟩ := f.shift (-j-i)
  have hv := (compose g.left_injective g.right_injective hT h).comp hR
  have hh : T (L (R (normed A (π i)))) = normed A (π i) := by
    rw [hr,show i+(-j-i) = -j by abel,← hq,← hs,hT.invol]
  have hu := fixed (ofConfig g) hv (i:=π i) hh
  have he : T (normed A (π k)) = L (normed A (π (k+(-j-i)))) := by
    have ha : T (L (R (normed A (π k)))) = normed A (π k) := hu _
    rw [hr] at ha
    rw [← ha,hT.invol]
  constructor
  · intro hv
    have hz := ht _ _ hv
    rw [he,hq] at hz
    have := π.injective (normed_inj g.left_injective (h.invol.injective hz))
    apply sub_eq_zero.mp
    rw [show i+j-(k+l) = -l-(k+(-j-i)) by abel,this,sub_self]
  intro hv
  obtain ⟨b,hb⟩ := g.direction (π i) (ρ j) (π k)
  have hn := ht _ _ hb
  have heq : k+(-j-i) = -l := by
    apply sub_eq_zero.mp
    rw [show k+(-j-i)-(-l) = k+l-(i+j) by abel,hv,sub_self]
  rw [he,heq,← hq] at hn
  rwa [normed_inj g.right_injective hn]

def Circular (s : Shape) (P : Fin m → V) (π : Fin s.size ≃ Fin m) :=
  ∃ x y, det x y ≠ 0 ∧ ∀ i, normed P (π i) = s.vertex x y i

theorem Circular.affine (h : Circular s A π) : s.Affine A π := by
  obtain ⟨x,y,hx,hy⟩ := h
  refine ⟨center A,x,y,hx,fun i => ?_⟩
  rw [← hy,normed,add_sub_cancel]

theorem Circular.opposite (h : Circular s A π) (i : Fin s.size) :
    normed A (π (i+s.half)) = -normed A (π i) := by
  obtain ⟨x,y,_,he⟩ := h
  rw [he,he,s.opposite]

theorem circles (g : Config A B D a) :
    ∃ s : Shape, ∃ π ρ, Circular s A π ∧ Circular s B ρ ∧ Indexed s D π ρ := by
  obtain ⟨s,π,hp⟩ := round (ofConfig g)
  obtain ⟨L,hL,_⟩ := g.mirror (π 0) (π 0)
  obtain ⟨ρ,hq⟩ := reflect_order g hL π
  exact ⟨s,π,ρ,hp.form,reflect_affine hp hL hq,reflect_indexed g hp hL hq⟩

/-- On coincident lists reversing each secant shows that the two
numberings differ by a translation. A single numbering then suffices. -/
theorem same_indexed (g : Config A A D a) (h : Indexed s D π ρ) :
    Indexed s D π π := by
  let r i := ρ.symm (π i)
  have he (i j k l) :
      area (D (π i) (π j)) (D (π k) (π l)) = 0 ↔ i+r j = k+r l := by
    simpa only [r,Equiv.apply_symm_apply] using h i (r j) k (r l)
  have hs (j) : r j = j + r 0 := by
    rw [← zero_add (r j),← he]
    change det _ _ = 0
    by_cases hj : (0 : Fin s.size) = j
    · rw [hj,det_self]
    rw [g.node _ _ (g.off _ _ (π.injective.ne hj)),
      g.node _ _ (g.off _ _ (π.injective.ne (Ne.symm hj))),← neg_sub (A (π j)),det_neg,det_self,neg_zero]
  intro i j k l
  rw [he,hs j,hs l,← add_assoc,← add_assoc,add_right_cancel_iff]

/-- A direction indexed by r is represented by the slot (0,r). -/
theorem Indexed.list {K : Type*} [Field K] {D : Fin m → Fin m → K × K}
    (h : Indexed s D π ρ) :
    ∃ dir : Fin s.size → K × K,
      (∀ b c, area (dir b) (dir c) = 0 ↔ b = c) ∧
      ∀ i j n, area (D (π i) (ρ j)) (dir n) = 0 ↔ i+j = n := by
  refine ⟨fun b => D (π 0) (ρ b),fun b c => ?_,fun i j n => ?_⟩
  · rw [h,zero_add,zero_add]
  rw [h,zero_add]

end StanleyM3.Polygon
