module
public import StanleyM3.Many.Divided

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}

def delta (y z : Fin m → T) (i : Fin m) := y i-z i

def mid (y z : Fin m → T) (i : Fin m) := y i+z i

def divided3 (y z : Fin m → T) (i : Fin m) := y i^2+y i*z i+z i^2

def slope (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) (i j : Fin m) :=
  (y i-z j).coeff (ρ i j) / (x i-x j).coeff (ρ i j)

def lead (x y z : Fin m → T) (f : ℕ) := edge x (delta y z) f 1

structure Grid (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) (f n : ℕ) : Prop
    extends Projective x y z f n where
  size : 4 ≤ m
  pos : 0<n
  pair : ∀ {i j}, i ≠ j → ρ i j = ρ j i
  different : ∃ i j, value x i ≠ value x j
  atX : ∀ {i j}, i ≠ j → Van (ρ i j) (x i-x j)
  neX : ∀ {i j}, i ≠ j → (x i-x j).coeff (ρ i j) ≠ 0
  atY : ∀ {i j}, i ≠ j → Van (ρ i j) (y i-z j)
  initial : lead x y z f ≠ 0

variable (p : Projective x y z f n)
include p

theorem Projective.one : Tests x (delta y z) f n 1 := by
  rw [show delta y z=jump y z 1 by funext i;rw [jump,delta,pow_one,pow_one]]
  exact p.tests 1

theorem Projective.two : Tests x (fun i => delta y z i * mid y z i) f n 2 := by
  have he : jump y z 2 = fun i => delta y z i*mid y z i := by
    funext i
    rw [jump,delta,mid];ring
  rw [← he]; exact p.tests _

theorem Projective.three : Tests x (fun i => delta y z i * divided3 y z i) f n 3 := by
  have he : jump y z 3 = fun i => delta y z i*divided3 y z i := by
    funext i
    rw [jump,delta,divided3];ring
  rw [← he]; exact p.tests _

omit p
variable (q : Grid x y z ρ f n)
include q

theorem Grid.regular (h : i ≠ j) :
    Term (ρ i j) (y i-z j) (slope x y z ρ i j*(x i-x j).coeff (ρ i j)) :=
  ⟨q.atY h,by rw [slope,div_mul_cancel₀ _ (q.neX h)]⟩

theorem Grid.reverse (h : i ≠ j) :
    Term (ρ i j) (z i-y j) (slope x y z ρ j i*(x i-x j).coeff (ρ i j)) := by
  have hh := q.regular h.symm
  rw [q.pair h.symm] at hh
  rw [← neg_sub (y j),← neg_sub (x j),coeff_neg,mul_neg]
  exact ⟨hh.low.opp,by rw [coeff_neg,hh.coeff]⟩

theorem Grid.den (i : Fin m) : Term f (Many.den x (delta y z) i) (lead x y z f) :=
  q.one.node q.pos _

end StanleyM3.Many
