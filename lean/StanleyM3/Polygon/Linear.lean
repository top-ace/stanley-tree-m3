module
public import StanleyM3.Disjoint.Panel

/-! An algebraic formulation of mutual exclusivity. This version does
not need a lower bound on the sizes of the marked variables.
Common higher mark terms are allowed. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
open StanleyM3.Disjoint Polynomial
variable {a m s c k n b : ℕ} {l h u v : Multiset RTree} {q : Alpha a m s c k l h u v}
variable {X₀ Y₀ : Fin m → RTree} {S : Finset ℕ} {D : ℕ → ℕ}
variable {f g h₀ : RTree → Series} {u₀ v₀ : ℚ} {α : Type} {label : RTree → α}

open MvPolynomial (pderiv)

/-- All second partials of a row difference in the specified marks
vanish. In particular, a branch that is affine jointly in the marks
satisfies this condition. -/
def LinearMarks (t : Multiset RTree) (S : Finset ℕ) :=
  ∀ x ∈ t, ∀ y ∈ t, ∀ i ∈ S, ∀ j ∈ S, pderiv j (pderiv i (x.Q-y.Q)) = 0

theorem linear_marks {t : Multiset RTree}
    (h : ∀ x ∈ t, ∀ i ∈ S, ∀ j ∈ S, pderiv j (pderiv i x.Q) = 0) : LinearMarks t S := by
  intro x hx y hy i hi j hj
  rw [map_sub,map_sub,h x hx i hi j hj,h y hy i hi j hj,sub_zero]

structure Columns (q : Alpha a m s c k l h u v) (b : ℕ) (S : Finset ℕ)
    (D : ℕ → ℕ) (f g h₀ : RTree → Series) : Prop where
  pos : 0 < b
  small : b ≤ k
  linear : LinearMarks (l+h) S
  bound : ∀ i ∈ S, D i ≤ b
  common : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, Close (D i) (deriv i x) (deriv i y)
  columns : S.image (geoB D) = {f,g,h₀}
  early : ∀ x ∈ l, ∀ y ∈ h, ¬Close (k-b+1) (g x) (g y)

theorem ofPanel (p : Panel q b S D f g h₀) : Columns q b S D f g h₀ := by
  refine ⟨p.pos,p.small,linear_marks ?_,p.bound,p.common,p.columns,p.early⟩
  intro x hx i hi j hj
  have hh := p.exclusive i hi
  have hh' := p.exclusive j hj
  exact quadratic_zero (q.maximal _ hx) (by omega) hh.1

namespace Columns
variable (p : Columns q b S D f g h₀)
include p

theorem restrict : ∃ T, Columns q b T D f g g := by
  let F : Finset (RTree → Series) := {f,g,g}
  let T := S.filter (fun i => geoB D i ∈ F)
  have hT : T ⊆ S := filter_subset _ _
  refine ⟨T,p.pos,p.small,
    fun x hx y hy i hi j hj => p.linear x hx y hy i (hT hi) j (hT hj),
    fun i hi => p.bound i (hT hi),fun x hx y hy i hi => p.common x hx y hy i (hT hi),?_,p.early⟩
  ext H
  constructor
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hi).2
  intro he
  have hf : H ∈ S.image (geoB D) := by
    rw [p.columns]
    simp only [mem_insert,mem_singleton] at he ⊢
    tauto
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,rfl⟩

theorem encoded : Marks encode b (l+h) S D := by
  refine ⟨encode_pure,p.bound,?_,?_,?_⟩
  · intro x hx y hy i hi
    apply encode_order
    rw [map_sub,map_sub]
    exact p.common _ hx _ hy _ hi
  · intro x hx y hy i hi j hj
    rw [p.linear x hx y hy i hi j hj,map_zero]
  intro x hx y hy i hi j hj z _
  rw [p.linear x hx y hy i hi j hj,map_zero]

theorem gen (F : RTree → Series) (hf : F ∈ ({f,g,h₀} : Finset (RTree → Series))) :
    Generated (l+h) (geoA b) S (geoB D) F := by
  rw [← p.columns] at hf
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
  exact Generated.slope _ hi

theorem gain (ha : Accurate (l+h) k f g h₀ u₀ v₀)
    {x : RTree} (hx : x ∈ l) {η : RTree → ℕ}
    (hη : ∀ y ∈ h, b+η y ≤ k ∧ Near (η y) (spot f g h₀ u₀ v₀ x) (spot f g h₀ u₀ v₀ y)) :
    Joint l h ((h.map η).sum+b) m (geoA b) S (geoB D) := by
  have hr (y) (hy : y ∈ h) (i) (hi : i ∈ S) :
      X^(D i + η y) ∣ base encode (pderiv i (y.Q-x.Q)) := by
    apply encode_order
    rw [map_sub,map_sub]
    obtain ⟨hn,hv⟩ := hη y hy
    obtain ⟨hf,hg,hh⟩ := ha.near (by simp [hx]) (by simp [hy]) (by omega) hv
    apply Close.symm
    apply skip_back (p.common x (by simp [hx]) y (by simp [hy]) i hi)
    change Close _ (geoB D i x) (geoB D i y)
    have hs := mem_image_of_mem (geoB D) hi
    rw [p.columns] at hs
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with h|h|h <;> rw [h] <;> assumption
  have ht := (p.encoded.gain q p.small hx (η := η)
    (fun y hy => ⟨(hη y hy).1,hr y hy⟩)).map reset
  simp only [bare,slope,skip_map,reset_base] at ht
  exact ht

end Columns

end StanleyM3.Polygon
