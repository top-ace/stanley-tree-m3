module
public import StanleyM3.Many.Network
public import StanleyM3.Many.WindowLaws

/-! A homogeneous pencil can be sampled along its second coordinate.
Its value at one and all first-coordinate choices determine the
same cost bound everywhere. -/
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

def pencilPoly (x y : Fin m → T) (a w : T) : T[X] :=
  ∏ i, (C (w-a*x i)-X*C (y i))

theorem pencil_eval (x y z : Fin m → T) (a w b : T) :
    (pencilPoly x y a w-pencilPoly x z a w).eval b =
      (gap x y z a b).eval w := by
  rw [pencilPoly,pencilPoly,eval_sub,eval_prod,eval_prod,gap,eval_sub,
    Moments.eval_rootsPoly,Moments.eval_rootsPoly]
  congr 1 <;> refine prod_congr rfl fun i _ => ?_ <;>
    rw [eval_sub,eval_C,eval_mul,eval_X,eval_C,line,sub_sub]

theorem homogeneous (x y z : Fin m → T) (a w c : T) :
    (gap x y z (c*a) c).eval (c*w) = c^m*(gap x y z a 1).eval w := by
  rw [gap,gap,eval_sub,eval_sub,Moments.eval_rootsPoly,Moments.eval_rootsPoly,
    Moments.eval_rootsPoly,Moments.eval_rootsPoly,mul_sub,
    show c^m = ∏ _ : Fin m,c by simp,← prod_mul_distrib,← prod_mul_distrib]
  congr 1 <;> refine prod_congr rfl fun i _ => ?_ <;> rw [line,line] <;> ring

theorem pencil_all (h : ∀ a w : T, Van n ((gap x y z a 1).eval w)) (a b w : T) :
    Van n ((gap x y z a b).eval w) := by
  let F := pencilPoly x y a w-pencilPoly x z a w
  have hh (c : ℚ) : Van n (F.eval (C c)) := by
    rw [show F = pencilPoly x y a w-pencilPoly x z a w from rfl,pencil_eval]
    by_cases hc : c=0
    · subst c
      rw [map_zero,gap,show line x y a 0 = line x z a 0 by funext i; simp [line],sub_self,eval_zero]
      exact .zero _
    have he (u : T) : C c*(C c⁻¹*u) = u := by
      rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
    have ht := homogeneous x y z (C c⁻¹*a) (C c⁻¹*w) (C c)
    rw [he,he] at ht
    rw [ht]
    exact (h _ _).left _
  obtain ⟨G,hG⟩ := sample hh
  rw [← pencil_eval,show pencilPoly x y a w-pencilPoly x z a w=F from rfl,hG,eval_mul,eval_C]
  exact dvd_mul_right _ _

theorem translate (h : ∀ a w : T, Van n ((gap x y z a 1).eval w))
    (a b w d : T) (u : ℕ) :
    Van (n+u) ((gap x y z a b).eval (w+X^u*d)-(gap x y z a b).eval w) := by
  apply lipschitz (pencil_all h a b)
  rw [add_sub_cancel_left]; exact dvd_mul_right _ _

end StanleyM3.Track
