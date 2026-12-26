module
public import StanleyM3.Many.Late

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

def constantAt (A : Fin m → T) (k : ℕ) := ∀ i j, (A i).coeff k=(A j).coeff k

def oneColumn (Z : Fin m → T) :=
  ∃ (c : Fin m → ℚ) (P : T), ∀ i j, Z i-Z j=P*C (c i-c j)

/-- Geometric specialization at a rational point, at the initial cut. -/
structure Instant (k d e u : ℕ) (A A' E B B' Z J : Fin m → T)
    (ρ : Fin m → Fin m → ℕ) : Prop extends Sheet d e u A A' E B B' Z J ρ where
  proper : ∀ i, (J i).natDegree < e
  unequal : ∀ i, A i ≠ A' i
  marked : ∀ i j, E i-E j=Z i-Z j+X^k*C ((A i).coeff k-(A j).coeff k)
  newmark : ∀ i, B i-B' i = Z i*J i+X^(k+e)*C ((A i-A' i).coeff (k+e))
  commonFactor : ∃ (U : T) (R : Fin m → T), U.coeff 0 ≠ 0 ∧
    (∀ i, (R i).natDegree < d) ∧ ∀ i, Z i=U*R i
  vary : ¬constantAt A k → ∃ P : T, ∀ i j,
    Van (k+e) ((A i-A j)-X^k*C ((A i).coeff k-(A j).coeff k)*P)
  earlier : constantAt A k → (¬∀ i j, Van (k+e) (A i-A j)) → oneColumn Z

open RTree

def GeoInput (a k d δ : ℕ) (x y : Fin m → RTree) : Prop :=
  ∃ (τ : ℕ → ℚ) (u : ℕ) (ρ : Fin m → Fin m → ℕ),
    Instant k d δ u (Arow τ x) (Arow τ y) (Erow τ (a-k) x)
      (Erow τ (a-k-δ) x) (Erow τ (a-k-δ) y)
      (pointAt τ x k) (newAt τ x y k δ) ρ

end StanleyM3.Many
