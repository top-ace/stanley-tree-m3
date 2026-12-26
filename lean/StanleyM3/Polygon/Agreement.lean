module
public import StanleyM3.Polygon.Projected

/-! Opposite permutations are uniquely determined by their constant
sums. This lets the auxiliary projection keep a third column without
changing the plane's circular order. -/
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

def mate (π : Fin σ.size ≃ Fin m) :=
  (π.symm.trans (Equiv.addRight σ.half)).trans π

theorem mate_apply (π : Fin σ.size ≃ Fin m) (i : Fin σ.size) :
    mate π (π i) = π (i+σ.half) := by simp [mate]

theorem across_iff : Across σ b π ρ X₀ Y₀ f ↔
    ∀ i j, Close b (f (X₀ i) + f (X₀ (mate π i))) (f (Y₀ j) + f (Y₀ (mate ρ j))) := by
  constructor
  · intro h i j
    obtain ⟨i,rfl⟩ := π.surjective i
    obtain ⟨j,rfl⟩ := ρ.surjective j
    rw [mate_apply,mate_apply]
    exact h i j
  intro h i j
  simpa only [mate_apply] using h (π i) (ρ j)

theorem Circular.injective {A : Fin m → V} (g : Circular σ A π) : Function.Injective A := by
  obtain ⟨x,y,hd,he⟩ := g
  intro i j h
  obtain ⟨i,rfl⟩ := π.surjective i
  obtain ⟨j,rfl⟩ := π.surjective j
  apply congrArg π
  apply σ.injective hd
  rw [← he,← he,normed,normed,h]

theorem unique_mate {A : Fin m → V} {p q : Equiv.Perm (Fin m)} {d e : V}
    (ha : Function.Injective A) (hp : ∀ i, A i + A (p i) = d)
    (hq : ∀ i, A i + A (q i) = e) : p = q := by
  ext i : 1
  apply ha
  apply add_left_cancel (a := A i)
  rw [hp,hq]
  have he : (m:ℚ) • d = (m:ℚ) • e := by
    have hh : ∑ _ : Fin m, d = ∑ _ : Fin m, e := by
      calc
        _ = ∑ j, (A j + A (p j)) := sum_congr rfl fun j _ => (hp j).symm
        _ = ∑ j, (A j + A (q j)) := by
          rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp p A,Equiv.sum_comp q A]
        _ = _ := sum_congr rfl fun j _ => hq j
    simpa [Nat.cast_smul_eq_nsmul] using hh
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))) he

theorem point_sum (hb : 0 < b) (hf : Across σ b π ρ X₀ Y₀ f)
    (hg : Across σ b π ρ X₀ Y₀ g) (u v : ℚ) (i j : Fin m) :
    let A := ground (spot f g g u v ∘ X₀)
    let B := ground (spot f g g u v ∘ Y₀)
    A i + A (mate π i) = B j + B (mate ρ j) := by
  have h₁ := (across_iff.mp hf i j).coeff hb
  have h₂ := (across_iff.mp hg i j).coeff hb
  rw [coeff_add,coeff_add] at h₁ h₂
  have he : atom f g g (X₀ i) 0 + atom f g g (X₀ (mate π i)) 0 =
      atom f g g (Y₀ j) 0 + atom f g g (Y₀ (mate ρ j)) 0 :=
    Prod.ext h₁ (Prod.ext h₂ h₂)
  simp only [ground,Function.comp_apply,spot_coeff,← read_add,he]

theorem reindex (hb : 0 < b) (hf : Across σ b π ρ X₀ Y₀ f)
    (hg : Across σ b π ρ X₀ Y₀ g) (hh : Across σ b π ρ X₀ Y₀ h₀)
    {δ : Fin m → Fin m → ℕ}
    (hu : Lift b (spot f g g u₀ v₀ ∘ X₀) (spot f g g u₀ v₀ ∘ Y₀) δ τ π' ρ') :
    Across τ b π' ρ' X₀ Y₀ h₀ := by
  let A := ground (spot f g g u₀ v₀ ∘ X₀)
  let B := ground (spot f g g u₀ v₀ ∘ Y₀)
  have h₁ (i j) : A i + A (mate π i) = B j + B (mate ρ j) := point_sum hb hf hg u₀ v₀ i j
  have h₂ (i j) : A i + A (mate π' i) = B j + B (mate ρ' j) := by
    obtain ⟨i,rfl⟩ := π'.surjective i
    obtain ⟨j,rfl⟩ := ρ'.surjective j
    rw [mate_apply,mate_apply]
    have he := hu.sums i j _ hb
    rw [coord_add,coord_add] at he
    exact he
  have hp := unique_mate hu.left.injective (fun i => h₁ i (ρ 0)) (fun i => h₂ i (ρ 0))
  have hq := unique_mate hu.right.injective (fun j => (h₁ (π 0) j).symm)
    (fun j => (h₂ (π 0) j).symm)
  rw [across_iff,← hp,← hq]
  exact across_iff.mp hh

end StanleyM3.Polygon
