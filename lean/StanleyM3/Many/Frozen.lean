module
public import StanleyM3.Many.Lift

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
variable (q : Rigid x y z ρ f n)
include q

theorem Rigid.rate_zero (hy : ∀ i, value y i=0) : rate x y z f = 0 := by
  have hh {i j : Fin m} (h : i ≠ j) :
      rate x y z f * (value x i+value x j) + offset x y z f = 0 := by
    rw [← q.second h,hy,hy,sub_zero,mul_zero]
  obtain ⟨i,j,hij⟩ := q.different
  have hn : i ≠ j := by rintro rfl;exact hij rfl
  have h₀ : (omitTwo i j).Nonempty := card_pos.mp
    (by have := card_omit hn; have := q.size;omega)
  obtain ⟨l,hl⟩ := h₀
  have h₁ := hh (mem_erase.mp hl).1
  have h₂ := hh (mem_erase.mp (mem_of_mem_erase hl)).1
  apply mul_right_cancel₀ (sub_ne_zero.mpr hij)
  rw [zero_mul];linear_combination h₂ - h₁

theorem Rigid.cubic_zero (hy : ∀ i, value y i=0) :
    Van (f+1) (moments x (jump y z 3) (m-3)) := by
  refine ((q.tests 3).all _).step ?_
  have h := q.rate_zero hy
  have hv : edge x (cubic y z) f 3=0 := by
    apply mul_right_cancel₀ (inv_ne_zero q.initial)
    rw [zero_mul,← div_eq_mul_inv];exact h
  have he : jump y z 3=cubic y z := by
    funext i;rw [jump,cubic,delta,divided3];ring
  rw [he];exact hv

end StanleyM3.Many
