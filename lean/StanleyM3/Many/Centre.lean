module
public import StanleyM3.Many.Means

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

def trim (x y : Fin m → T) (α β : ℚ) (i : Fin m) :=
  y i - C α*x i - C β

theorem trim_eval (x y z : Fin m → T) (α β : ℚ) (a b w : T) :
    (gap x (trim x y α β) (trim x z α β) a b).eval w =
    (gap x y z (a-b*C α) b).eval (w+b*C β) := by
  simp only [gap,eval_sub,eval_rootsPoly,line,trim]
  congr 1 <;> exact prod_congr rfl fun _ _ => by ring

theorem trim_delta (x y z : Fin m → T) (α β : ℚ) :
    delta (trim x y α β) (trim x z α β)=delta y z := by
  funext i;rw [delta,trim,trim,delta];ring

variable (q : Grid x y z ρ f n)
include q

theorem Grid.trim_term (h : i ≠ j) (α β : ℚ) :
    Term (ρ i j) (trim x y α β i-trim x z α β j)
      ((slope x y z ρ i j-α)*(x i-x j).coeff (ρ i j)) := by
  have hc : Term (ρ i j) (C α*(x i-x j)) (α*(x i-x j).coeff (ρ i j)) :=
    ⟨(q.atX h).left _,coeff_C_mul _⟩
  rw [sub_mul,trim,trim,show y i-C α*x i-C β-(z j-C α*x j-C β)=
    y i-z j-C α*(x i-x j) by ring]
  exact (q.regular h).sub hc

theorem Grid.trim_slope (h : i ≠ j) (α β : ℚ) :
    slope x (trim x y α β) (trim x z α β) ρ i j=slope x y z ρ i j-α := by
  rw [slope,(q.trim_term h α β).coeff,mul_div_cancel_right₀ _ (q.neX h)]

theorem Grid.shear (α β : ℚ) :
    Grid x (trim x y α β) (trim x z α β) ρ f n := by
  refine ⟨⟨?_,?_⟩,q.size,q.pos,q.pair,q.different,q.atX,q.neX,fun h =>
    (q.trim_term h α β).low,?_⟩
  · intro a b w
    rw [trim_eval]; exact q.low ..
  · intro a b w w'
    rw [trim_eval,trim_eval];exact q.stable ..
  rw [lead,trim_delta];exact q.initial

theorem Grid.center :
    ∃ α β, (∀ i, value (mid (trim x y α β) (trim x z α β)) i = 0) ∧
      ∀ i j, i ≠ j → slope x (trim x y α β) (trim x z α β) ρ j i =
        -slope x (trim x y α β) (trim x z α β) ρ i j := by
  let b : Fin m := ⟨0,by have := q.size;omega⟩
  let α := meanRate x y z f / 2
  let β := value (mid y z) b / 2 - α*value x b
  refine ⟨α,β,?_,?_⟩
  · intro i
    have hh : meanRate x y z f*(value x i-value x b) =
        value (mid y z) i-value (mid y z) b := by
      by_cases h : i=b
      · simp [h]
      rw [← q.mean h,q.mid_eq h]
    unfold β α
    simp only [value,mid,trim,coeff_add,coeff_sub,coeff_C_zero,coeff_C_mul] at hh ⊢
    linear_combination -hh
  intro i j h
  rw [q.trim_slope h.symm,q.trim_slope h]
  unfold α
  linear_combination q.mean h

end StanleyM3.Many
