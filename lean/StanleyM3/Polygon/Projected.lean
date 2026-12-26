module
public import StanleyM3.Polygon.Frame
public import StanleyM3.Polygon.Linear

/-! Read two or three normalized columns in a faithful rational
projection. Circular indices and the lifted opposite sums are
recorded separately so a third coordinate can be retained. -/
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

def Across (σ : Shape) (b : ℕ) (π ρ : Fin σ.size ≃ Fin m)
    (X₀ Y₀ : Fin m → RTree) (f : RTree → Series) :=
  ∀ i j, Close b (f (X₀ (π i)) + f (X₀ (π (i+σ.half))))
    (f (Y₀ (ρ j)) + f (Y₀ (ρ (j+σ.half))))

theorem project_frame (p : Columns q b S D f g h₀)
    (ha : Accurate (l+h) k f g h₀ u₀ v₀) (ix : Index label l h X₀ Y₀) (hm : 4≤m)
    (hf : ∀ i, (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0)
    (hg : ∃ i, (g (X₀ i)).coeff 0 ≠ (g (Y₀ i)).coeff 0)
    (hv : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0) :
    ∃ w δ, Frame m (w+b) w (spot f g h₀ u₀ v₀ ∘ X₀) (spot f g h₀ u₀ v₀ ∘ Y₀) δ := by
  choose! δ hδ hc using fun x hx y hy =>
    ha.contact p.pos p.small hx hy (p.early x hx y hy)
  let z : Fin m := ⟨0,by omega⟩
  let w := (h.map (δ (X₀ z))).sum
  have he := p.gain ha (η := δ (X₀ z)) (ix.mem_left z)
    (fun y hy => ⟨hδ _ (ix.mem_left z) _ hy,(hc _ (ix.mem_left z) _ hy).low⟩)
  obtain ⟨h₁,h₂⟩ := tests ix.left ix.right he (p.gen f (by simp)) (p.gen g (by simp))
    (p.gen h₀ (by simp)) u₀ v₀
  exact ⟨w,fun i j => δ (X₀ i) (Y₀ j),hm,ha.wide q.positive ix hf hg hv,
    fun i j => hc _ (ix.mem_left i) _ (ix.mem_right j),Nat.lt_add_of_pos_right p.pos,
    ⟨z,(listed_sum ix.right _).symm⟩,h₁,h₂⟩

theorem project_sums (ha : Accurate (l+h) k f g h₀ u₀ v₀) (ix : Index label l h X₀ Y₀)
    (hb : b ≤ k)
    (hs : Sums σ b (spot f g h₀ u₀ v₀ ∘ X₀) (spot f g h₀ u₀ v₀ ∘ Y₀) π ρ) :
    Across σ b π ρ X₀ Y₀ f ∧ Across σ b π ρ X₀ Y₀ g ∧ Across σ b π ρ X₀ Y₀ h₀ := by
  have he i j := ha.four (ix.left_all (π i)) (ix.left_all (π (i+σ.half)))
    (ix.right_all (ρ j)) (ix.right_all (ρ (j+σ.half))) hb (hs i j)
  exact ⟨fun i j => (he i j).1,fun i j => (he i j).2.1,fun i j => (he i j).2.2⟩

end StanleyM3.Polygon
