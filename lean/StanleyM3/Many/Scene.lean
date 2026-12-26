module
public import StanleyM3.Many.LinearTests

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

/-- The two column recovery statements and the initial geometric data. -/
structure Scene (k d e u : ℕ) (A A' E B B' Z J : Fin m → T)
    (ρ : Fin m → Fin m → ℕ) : Prop extends Instant k d e u A A' E B B' Z J ρ where
  base : d≤k
  uniform : ∀ i j, Van k (A i-A' j)
  start : ∀ i, Van (k+e) (A i-A' i)
  extra : ∀ i, Van (2*k-u+1) (A i-A' i)
  firstColumn : ∀ i c n, c≤k →
    (∀ z, Van n (atLine A A' E B B' i (X^c*z) 0)) →
    ∀ w z, Van n (spread A A' E B B' w (X^c*z) 0)
  secondColumn : ∀ i c g n, c≤k → g≤k →
    (∀ z v, Van n (atLine A A' E B B' i (X^c*z) (X^g*v))) →
    ∀ w z v, Van n (spread A A' E B B' w (X^c*z) (X^g*v))

open RTree M3 StanleyM3.Path
open Cross (Mismatch heights orders underneath)
variable {s w H J δ : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {τ : ℕ → ℚ} {t : RTree}

theorem scene {u : ℕ} {ρ : Fin m → Fin m → ℕ}
    (q : Mismatch a m s c k w H k d e δ l h v v' x y W P)
    (g : Instant k d δ u (Arow τ x) (Arow τ y) (Erow τ (a-k) x)
      (Erow τ (a-k-δ) x) (Erow τ (a-k-δ) y)
      (pointAt τ x k) (newAt τ x y k δ) ρ) :
    Scene k d δ u (Arow τ x) (Arow τ y) (Erow τ (a-k) x)
      (Erow τ (a-k-δ) x) (Erow τ (a-k-δ) y)
      (pointAt τ x k) (newAt τ x y k δ) ρ := by
  have hh := q.beyond
  have hc := chart q g.size
  have hd := q.height
  have he : e=H := (q.history.resolve_right (by have := q.positive_e;omega)).2
  have hu : H≤u := by
    obtain ⟨i,j,hij,hr⟩ := g.achieved
    have h₁ := (g.e_order _ _ hij).2
    have h₂ := readAt_low τ (q.slope_contact hij).1
    rw [map_sub] at h₂
    have := q.drop_bounds hij
    exact le_of_not_gt (fun h => h₁ (h₂.at_zero (by omega)))
  refine ⟨g,q.width,raw_low q τ,fun i => (diag_low q τ i).down (q.limit i),
    fun i => (diag_low q τ i).down (by have := q.sharp_order i;have := g.size;have := q.limit i;have := q.distance;omega),
    fun i c n h => hc.one τ i (by omega),fun i c g n h h' => hc.two τ i (by omega) (by omega)⟩

end StanleyM3.Many
