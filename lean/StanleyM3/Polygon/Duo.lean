module
public import StanleyM3.Polygon.Plane
public import StanleyM3.Disjoint.Mirror

/-! Circular opposite sums on the actual new and earlier columns.
The old and new lists carry the same opposite permutation under
the type matching. -/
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
variable {σ τ : Shape} {π ρ : Fin σ.size ≃ Fin m} {π' ρ' : Fin τ.size ≃ Fin m}
variable {r t : Record q} {e w d : ℕ} {p₀ : Fin m → ℕ}

theorem common_mate (z : Duo r e w X₀ Y₀ p₀) (hd : Width r e d X₀)
    (hB : Across σ b π ρ X₀ Y₀ (newColumn r e d)) (hb : e ≤ d+b) :
    mate π = mate ρ := by
  have hh : Twin (d+b) X₀ Y₀ (mate π) (mate ρ) (r.B e) := by
    intro i j
    exact unscale_pair (z.B_close hd (z.left_all i) (z.right_all j))
      (z.B_close hd (z.left_all (mate π i)) (z.right_all (mate ρ j)))
      (across_iff.mp hB i j)
  exact Equiv.ext (congrFun (z.same_opposite hh hb))

theorem duo_width (z : Duo r e w X₀ Y₀ p₀) (hd : Width r e d X₀)
    (view : View r t) (hm : 4 ≤ m)
    (hp : ∃ i, t.γ (Y₀ i) ≠ t.γ (X₀ i)) :
    (m=4 ∨ m=6) ∧ ∃ σ π ρ,
      Lifted (t.geo+1) X₀ Y₀ (newColumn r e d) (oldColumn t) (oldColumn r) σ π ρ ∧
      mate π = mate ρ := by
  obtain ⟨f,g,h₀,ht,hf,hg,hh⟩ := z.panel hd view
  have h₁ (i) : (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0 := by
    rw [hf _ (z.left_all i),hf _ (z.right_all i),z.new_paired hd]
  have h₂ : ∃ i, (g (X₀ i)).coeff 0 ≠ (g (Y₀ i)).coeff 0 := by
    obtain ⟨i,hi⟩ := hp
    refine ⟨i,fun he => hi (sub_eq_zero.mp ?_)⟩
    rw [hg _ (z.left_all i),hg _ (z.right_all i)] at he
    rw [← old_head view.trail (z.left_all i) (z.right_all i),he,sub_self]
  have h₃ : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0 := by
    obtain ⟨i,j,hij⟩ := z.new_varies hd
    exact ⟨i,j,by rw [hf _ (z.left_all i),hf _ (z.left_all j)]; exact hij⟩
  obtain ⟨hc,σ,π,ρ,hu⟩ := directionslift_exact (ofPanel ht) z.toIndex hm h₁ h₂ h₃
  have hv := hu.congr z.toIndex hf hg hh
  exact ⟨hc,σ,π,ρ,hv,common_mate z hd hv.first
    (by have := z.next.bounded; have := view.geo; omega)⟩

/-- The full result for a matched step, with the first variation order
provided by the segment itself. The earlier mark may be the mark at
the current record. -/
theorem duo (z : Duo r e w X₀ Y₀ p₀) (view : View r t) (hm : 4 ≤ m)
    (hp : ∃ i, t.γ (Y₀ i) ≠ t.γ (X₀ i)) :
    (m=4 ∨ m=6) ∧ ∃ d, Width r e d X₀ ∧ d<t.geo ∧ ∃ σ π ρ,
      Lifted (t.geo+1) X₀ Y₀ (newColumn r e d) (oldColumn t) (oldColumn r) σ π ρ ∧
      mate π = mate ρ := by
  obtain ⟨d,hd⟩ := z.width
  obtain ⟨hc,h⟩ := duo_width z hd view hm hp
  exact ⟨hc,d,hd,by have := z.next.bounded; have := view.geo; have := hd.bound; omega,h⟩

end StanleyM3.Polygon
