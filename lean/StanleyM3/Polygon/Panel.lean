module
public import StanleyM3.Polygon.Agreement

/-! Lifting three columns. Every faithful rational specialization of the
first two columns admits circular orders. Their opposite sums agree
to the full precision in all three original columns. -/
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

structure Aligned (b : ℕ) (X₀ Y₀ : Fin m → RTree) (f g h₀ : RTree → Series)
    (u₀ v₀ : ℚ) (σ : Shape) (π ρ : Fin σ.size ≃ Fin m) : Prop where
  directions : ∃ δ, Lift b (spot f g g u₀ v₀ ∘ X₀) (spot f g g u₀ v₀ ∘ Y₀) δ σ π ρ
  first : Across σ b π ρ X₀ Y₀ f
  second : Across σ b π ρ X₀ Y₀ g
  third : Across σ b π ρ X₀ Y₀ h₀

theorem directions_at (p : Columns q b S D f g h₀)
    (ix : Index label l h X₀ Y₀) (hm : 4 ≤ m)
    (hf : ∀ i, (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0)
    (hg : ∃ i, (g (X₀ i)).coeff 0 ≠ (g (Y₀ i)).coeff 0)
    (hv : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0)
    (ha : Accurate (l+h) k f g g u₀ v₀) :
    (m=4 ∨ m=6) ∧ ∃ σ π ρ, Aligned b X₀ Y₀ f g h₀ u₀ v₀ σ π ρ := by
  obtain ⟨u,v,ht⟩ := accurate (l+h) k f g h₀
  obtain ⟨_,_,h₁⟩ := project_frame p ht ix hm hf hg hv
  obtain ⟨_,_,_,_,hw⟩ := frame_lift h₁ rfl
  obtain ⟨ha₁,ha₂,ha₃⟩ := project_sums ht ix p.small hw.sums
  obtain ⟨S',hp⟩ := p.restrict
  obtain ⟨_,δ,h₂⟩ := project_frame hp ha ix hm hf hg hv
  obtain ⟨hc,τ,π,ρ,hl⟩ := frame_lift h₂ rfl
  obtain ⟨hb₁,hb₂,_⟩ := project_sums ha ix hp.small hl.sums
  exact ⟨hc,τ,π,ρ,⟨δ,hl⟩,hb₁,hb₂,reindex hp.pos ha₁ ha₂ ha₃ hl⟩

/-- Set b=r₀+1. Columns are the normalized derivatives in the panel,
and any common shifts may be restored after forming the sums. -/
theorem directionslift (p : Panel q b S D f g h₀)
    (ix : Index label l h X₀ Y₀) (hm : 4 ≤ m)
    (hf : ∀ i, (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0)
    (hg : ∃ i, (g (X₀ i)).coeff 0 ≠ (g (Y₀ i)).coeff 0)
    (hv : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0) :
    (m=4 ∨ m=6) ∧ ∃ u₀ v₀, Accurate (l+h) k f g g u₀ v₀ ∧
      ∃ σ π ρ, Aligned b X₀ Y₀ f g h₀ u₀ v₀ σ π ρ := by
  obtain ⟨u,v,ha⟩ := accurate (l+h) k f g g
  obtain ⟨h,h'⟩ := directions_at (ofPanel p) ix hm hf hg hv ha
  exact ⟨h,u,v,ha,h'⟩

end StanleyM3.Polygon
