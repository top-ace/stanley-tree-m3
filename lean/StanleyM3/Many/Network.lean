module
public import StanleyM3.Many.Scene

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

structure Network (k d e u w W : ℕ) (A A' E B B' Z J : Fin m → T)
    (ρ : Fin m → Fin m → ℕ) : Prop extends Scene k d e u A A' E B B' Z J ρ where
  regularD : Tests E (delta A A') w 1 1
  regularV : Tests E (delta B B') W 1 1
  headD : edge E (delta A A') w 1 ≠ 0
  headV : edge E (delta B B') W 1 ≠ 0

def Tracks (A E : Fin m → T) (k e u : ℕ) : Prop :=
  ∀ b : Fin m, ∃ (α : ℚ) (F : T), α≠0 ∧ F.coeff 0=1 ∧
    (∀ i, (A i).coeff k-(A b).coeff k=α*(E i-E b).coeff u) ∧
    ∀ i, Van (u+e) ((E i-E b) - X^u*C ((E i-E b).coeff u)*F)

end StanleyM3.Many
