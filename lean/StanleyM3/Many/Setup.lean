module
public import StanleyM3.Many.Opposite

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

abbrev T := Polynomial ℚ

def pencil (A E B : Fin m → T) (w z v : T) : T :=
  ∏ i, (w + A i + z * E i + v * B i)

def spread (A A' E B B' : Fin m → T) (w z v : T) : T :=
  pencil A E B w z v - pencil A' E B' w z v

/-- The strip of allowed original weights recovers the product on freeing the
largest variable. The other two marks have costs 1 and g+1 respectively. -/
def Strip (d : ℕ) (A A' E B B' : Fin m → T) : Prop :=
  ∀ (i : Fin m) (g n : ℕ), g+1 < d →
    (∀ z v : T, X^n ∣ ∏ j, (A i-A' j + X*z*(E i-E j) + X^(g+1)*v*(B i-B' j))) →
    ∀ w z v : T, X^n ∣ spread A A' E B B' w (X*z) (X^(g+1)*v)

/-- The input is over one rational evaluation of the unmarked variables.
The polynomial J may have degree e. Its constant term must vanish. -/
structure Sheet (d e u : ℕ) (A A' E B B' Z J : Fin m → T)
    (ρ : Fin m → Fin m → ℕ) : Prop where
  size : 4 ≤ m
  pos : 0 < e
  low : e ≤ u
  wide : u < d
  symm : ∀ i j, ρ i j = ρ j i
  between : ∀ i j, i ≠ j → u ≤ ρ i j ∧ ρ i j < d
  achieved : ∃ i j, i ≠ j ∧ ρ i j = u
  e_order : ∀ i j, i ≠ j →
    X^(ρ i j) ∣ E i-E j ∧ (E i-E j).coeff (ρ i j) ≠ 0
  z_order : ∀ i j, i ≠ j →
    X^(ρ i j) ∣ Z i-Z j ∧ (Z i-Z j).coeff (ρ i j) ≠ 0
  z_unit : ∀ i, (Z i).coeff 0 ≠ 0
  raw : ∀ i j, X^d ∣ A i-A' j
  diagonal : ∀ i, X^(d+e) ∣ A i-A' i
  common : ∀ i j, X ∣ B i-B' j
  attach : ∀ i, X^(d+e) ∣ (B i-B' i)-Z i*J i
  short : ∀ i, (J i).natDegree ≤ e
  wrong : ∃ i, J i ≠ 0
  strip : Strip d A A' E B B'

end StanleyM3.Many
