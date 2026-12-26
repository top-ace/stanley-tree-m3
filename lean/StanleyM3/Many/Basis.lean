module
public import StanleyM3.Many.Pivot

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
variable {x' y' z' : Fin m → T} {p q : T}

structure Basis (x y z x' y' z' : Fin m → T) (ρ : Fin m → Fin m → ℕ) (d e u c : ℕ)
    (p q : T) : Prop extends Pivot x y z ρ d e u c p q where
  reduced : ∀ i j, x i-x j = X^u*(x' i-x' j)
  rotated : ∀ i j, rotate p q c x y i-rotate p q c x z j = X^(2*u)*(y' i-z' j)
  tests : matchedPowers x' y' z' (m*(d-u)+u)

theorem Pivot.all_low (w : Pivot x y z ρ d e u c p q) (i j : Fin m) :
    Van (2*u) (rotate p q c x y i-rotate p q c x z j) := by
  have hv (a b : Fin m) (h : a≠b) :=
    (w.adjusted a b h).down (show 2*u ≤ ρ a b+u by have := (w.within _ _ h).1;omega)
  by_cases h : i=j
  · subst j
    obtain ⟨a,ha,b,hb,h₁⟩ := one_lt_card.mp (show 1 < (univ.erase i).card by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];have := w.size;omega)
    exact ((hv i a (mem_erase.mp ha).1.symm).trans (hv b a h₁.symm).symm).trans
      (hv b i (mem_erase.mp hb).1)
  exact hv i j h

theorem Pivot.basis (w : Pivot x y z ρ d e u c p q) :
    ∃ x' y' z', Basis x y z x' y' z' ρ d e u c p q := by
  let l : Fin m := ⟨0,by have := w.size;omega⟩
  have hh (i : Fin m) : Van u (x i-x l) := by
    by_cases hi : i=l
    · rw [hi,sub_self];exact Van.zero _
    exact (w.xx i l hi).down (w.within _ _ hi).1
  let R := rotate p q c x z l
  choose x' hx using (fun i => (hh i).dvd)
  choose y' hy using (fun i => (w.all_low i l).dvd)
  choose z' hz using (fun i => ((w.all_low l i).symm.trans (w.all_low l l)).dvd)
  refine ⟨x',y',z',w,?_,?_,?_⟩
  · intro i j
    rw [mul_sub,← hx,← hx,sub_sub_sub_cancel_right]
  · intro i j
    rw [mul_sub,← hy,← hz,sub_sub_sub_cancel_right]
  intro a b k hk
  let S := X^u*a-b*X^c*q
  let T' := b*X^c*p
  let U := X^u*a*x l+b*R
  refine w.test S T' U (line x' y' a b) (line x' z' a b) (w.close.left _) ?_ ?_ k hk
  · intro i
    rw [line,line,mul_add,mul_left_comm _ a,mul_left_comm _ b,← hy,
      show X^(2*u)*x' i=X^u*(x i-x l) by rw [hx,two_mul,pow_add,mul_assoc]]
    unfold S T' U R rotate
    ring
  intro i
  rw [line,line,mul_add,mul_left_comm _ a,mul_left_comm _ b,← hz,
    show X^(2*u)*x' i=X^u*(x i-x l) by rw [hx,two_mul,pow_add,mul_assoc]]
  unfold S T' U R rotate
  ring

end StanleyM3.Many
