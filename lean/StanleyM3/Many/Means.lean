module
public import StanleyM3.Many.Grid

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
variable (q : Grid x y z ρ f n)
include q

theorem Grid.mean_term (h : i ≠ j) :
    Term (ρ i j) (mid y z i-mid y z j) ((slope x y z ρ i j+slope x y z ρ j i)*
      (x i-x j).coeff (ρ i j)) := by
  rw [add_mul,mid,mid,show y i+z i-(y j+z j)=y i-z j+(z i-y j) by ring]
  exact (q.regular h).add (q.reverse h)

theorem Grid.diff_term (h : i ≠ j) :
    Term (ρ i j) (delta y z i+delta y z j) ((slope x y z ρ i j-slope x y z ρ j i)*
      (x i-x j).coeff (ρ i j)) := by
  rw [sub_mul,delta,delta,show y i-z i+(y j-z j)=y i-z j-(z i-y j) by ring]
  exact (q.regular h).sub (q.reverse h)

theorem Grid.mid_eq (h : i ≠ j) :
    (slope x y z ρ i j+slope x y z ρ j i) * (value x i-value x j)=
      value (mid y z) i-value (mid y z) j := by
  rw [value,value,value,value,← coeff_sub,← coeff_sub]
  rcases (ρ i j).eq_zero_or_pos with he|he
  · rw [← he,(q.mean_term h).coeff]
  rw [(q.atX h).at_zero he,(q.mean_term h).low.at_zero he,mul_zero]

theorem Grid.chord (h : i ≠ j) :
    (slope x y z ρ i j-slope x y z ρ j i) * (value x i-value x j)=
      value (delta y z) i+value (delta y z) j := by
  rw [value,value,value,value,← coeff_sub,← coeff_add]
  rcases (ρ i j).eq_zero_or_pos with he|he
  · rw [← he,(q.diff_term h).coeff]
  rw [(q.atX h).at_zero he,(q.diff_term h).low.at_zero he,mul_zero]

def meanRate (x y z : Fin m → T) (f : ℕ) : ℚ :=
  edge x (fun i => delta y z i * mid y z i) f 2 / lead x y z f

theorem Grid.mean (h : i ≠ j) :
    slope x y z ρ i j + slope x y z ρ j i = meanRate x y z f := by
  have hh := q.one.secant q.two q.pos h (q.atX h).term (q.mean_term h)
  rw [q.two.erase_front q.pos (by have := card_omit h;omega)] at hh
  rw [meanRate,eq_div_iff q.initial]
  apply mul_left_cancel₀ (q.neX h)
  rw [hh,lead];ring

end StanleyM3.Many
