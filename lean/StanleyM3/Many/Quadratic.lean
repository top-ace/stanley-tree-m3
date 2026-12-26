module
public import StanleyM3.Many.Centre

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

structure Rigid (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) (f n : ℕ) : Prop
    extends Grid x y z ρ f n where
  centered : ∀ i, value (mid y z) i = 0
  antisymm : ∀ {i j}, i ≠ j → slope x y z ρ j i = -slope x y z ρ i j

def cubic (y z : Fin m → T) (i : Fin m) := delta y z i * divided3 y z i

def rate (x y z : Fin m → T) (f : ℕ) := edge x (cubic y z) f 3 / lead x y z f

def offset (x y z : Fin m → T) (f : ℕ) := (edge x (cubic y z) f 2 -
  (∑ l,value x l) * edge x (cubic y z) f 3) / lead x y z f

variable (q : Rigid x y z ρ f n)
include q

theorem Rigid.negative (i : Fin m) : value z i= -value y i := by
  have h := q.centered i
  rw [value,mid,coeff_add] at h
  unfold value
  linarith

theorem Rigid.first (h : i ≠ j) :
    slope x y z ρ i j * (value x i-value x j)=value y i+value y j := by
  have hh := q.chord h
  rw [q.antisymm h] at hh
  have hv (i) : value (delta y z) i = value y i-value z i := coeff_sub ..
  rw [hv,hv,q.negative,q.negative] at hh
  linear_combination hh/2

theorem Rigid.cubic_term (h : i ≠ j) :
    Term (ρ i j) (divided3 y z i-divided3 y z j)
      (slope x y z ρ i j*(value y i-value y j)*(x i-x j).coeff (ρ i j)) := by
  have hh := ((q.regular h).mul (Term.zero (y i+z j+z i))).add
    ((q.reverse h).mul (Term.zero (z i+y j+z j)))
  rw [add_zero,q.antisymm h,coeff_add,coeff_add,coeff_add,coeff_add] at hh
  have h₁ := q.negative i
  have h₂ := q.negative j
  unfold value at h₁ h₂ ⊢
  rw [h₁,h₂] at hh
  unfold divided3
  convert hh using 1 <;> ring

theorem Rigid.second (h : i ≠ j) :
    slope x y z ρ i j*(value y i-value y j) =
      rate x y z f*(value x i+value x j)+offset x y z f := by
  have hh := q.one.secant q.three q.pos h (q.atX h).term (q.cubic_term h)
  rw [q.three.erase_second q.pos (by have := card_omit h;omega) (by decide),
    sum_omit _ h] at hh
  rw [rate,offset,div_mul_eq_mul_div,← add_div,eq_div_iff q.initial]
  apply mul_left_cancel₀ (q.neX h)
  unfold cubic lead
  linear_combination -hh

end StanleyM3.Many
