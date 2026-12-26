module
public import StanleyM3.Polygon.Circle
public import StanleyM3.Disjoint.Opposite

/-! Lift opposite vertices in the actual circular orders. The reduced
directions retain their indices i+j, even at coincident residues. -/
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
variable {A₀ B₀ : Fin m → Path2} {N l : ℕ} {δ : Fin m → Fin m → ℕ}

def Sums (s : Shape) (n : ℕ) (A B : Fin m → Path2) (π ρ : Fin s.size ≃ Fin m) :=
  ∀ i j, Near n (A (π i) + A (π (i+s.half))) (B (ρ j) + B (ρ (j+s.half)))

theorem lift_sums (g : Frame m N l A₀ B₀ δ) (hn : N=l+n)
    (h : Config (ground A₀) (ground B₀) (diff A₀ B₀ δ) a)
    (ha : Circular s (ground A₀) π) (hb : Circular s (ground B₀) ρ) :
    Sums s n A₀ B₀ π ρ := by
  intro i j
  have hu := ha.opposite i
  have hv := hb.opposite j
  have he := (congrArg Neg.neg hu).trans (neg_neg _)
  have hx := g.parallel_sum hn h hu hv
  have hy := g.parallel_sum hn h he.symm hv
  rw [add_comm (A₀ (π (i+s.half)))] at hy
  refine independent ?_ hx hy
  rw [red_zero,red_zero]
  exact h.col _ _ _ (h.opposite_neq hu)

/-- Circular orders for both lists, including their residue polygons,
the direction index and the precision on all opposite sums. -/
structure Lift (n : ℕ) (A B : Fin m → Path2) (δ : Fin m → Fin m → ℕ)
    (s : Shape) (π ρ : Fin s.size ≃ Fin m) : Prop where
  left : Circular s (ground A) π
  right : Circular s (ground B) ρ
  indexed : Indexed s (diff A B δ) π ρ
  sums : Sums s n A B π ρ

theorem ground_comp (A : Fin m → Path2) (p : Equiv.Perm (Fin m)) :
    ground (A ∘ p) = ground A ∘ p := rfl

theorem normed_comp (A : Fin m → V) (p : Equiv.Perm (Fin m)) :
    normed (A ∘ p) = normed A ∘ p := by
  have hc : center (A ∘ p) = center A := by
    simp only [center,Function.comp_apply,Equiv.sum_comp p A]
  funext i
  rw [normed,hc]; rfl

theorem frame_lift (g : Frame m N l A₀ B₀ δ) (hn : N=l+n) :
    (m=4 ∨ m=6) ∧ ∃ (s : Shape), ∃ π ρ, Lift n A₀ B₀ δ s π ρ := by
  obtain ⟨p,a,h⟩ := g.rigid
  obtain ⟨s,π,ρ,ha,hb,hi⟩ := circles h
  have hs := lift_sums (g.perm p) hn h ha hb
  refine ⟨s.cardinal π,s,π,ρ.trans p,ha,?_,hi,hs⟩
  obtain ⟨x,y,hxy,hh⟩ := hb
  rw [ground_comp] at hh
  simp_rw [normed_comp] at hh
  exact ⟨x,y,hxy,hh⟩

end StanleyM3.Polygon
