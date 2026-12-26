module
public import StanleyM3.Track.Factor

/-! The first scale produces a single unit polynomial, simultaneously
for every base point. The second scale is Track.opposite. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Track
open Polynomial Finset StanleyM3.Many
open scoped Classical
variable {m n k a b c d e f r h u g w W : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {x y z : Fin m → T} {D L : Fin m → T}
variable {p q t : T} {α β γ : ℚ}

theorem affine (q : Network k d e u w W A A' E B B' Z J ρ)
    (h : ¬constantAt A k) : Tracks A E k e u := by
  obtain ⟨x,R,V,hR,he,hv⟩ := first_coordinates q h
  obtain ⟨α,F,hα,hF,hx,hy⟩ := factorize h q.pos hR hv
  intro b
  have hc i : (E i-E b).coeff u = (x i-x b).coeff 0 := by
    rw [he,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self]
  refine ⟨α,F,hα,hF,fun i => ?_,fun i => ?_⟩
  · rw [hc]; exact hx i b
  rw [hc,he,mul_assoc,← mul_sub]
  exact (hy i b).scale u

end StanleyM3.Track
