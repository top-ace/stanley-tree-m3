module
public import StanleyM3.Many.Return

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

/-- A product window on a pencil of arrays. Only one row is needed
to normalize the entire difference. -/
structure Window (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) (u n : ℕ) : Prop where
  size : 4 ≤ m
  pos : 0<u
  precision : 0<n
  pair : ∀ i j, i≠j → ρ i j=ρ j i
  between : ∀ i j, i≠j → u ≤ ρ i j
  attained : ∃ i j, i≠j ∧ ρ i j=u
  xx : ∀ i j, i≠j → Van (ρ i j) (x i-x j)
  sharp : ∀ i j, i≠j → (x i-x j).coeff (ρ i j) ≠ 0
  yz : ∀ i j, i≠j → Van (ρ i j) (y i-z j)
  first : ∃ i w t, Term w (den x (delta y z) i) t ∧ t ≠ 0 ∧
    (∀ a b c, Van w ((gap x y z a b).eval c)) ∧
    (∀ a b c d, Van (w+n) ((gap x y z a b).eval (c+X^u*d)-(gap x y z a b).eval c))

theorem gap_shift {x' y' z' : Fin m → T} {a b : T}
    (hx : ∀ i, x i = a+X^u*x' i) (hy : ∀ i, y i = b+X^u*y' i)
    (hz : ∀ i, z i = b+X^u*z' i) (p q w : T) :
    (gap x y z p q).eval (p*a+q*b+X^u*w) = X^(m*u)*(gap x' y' z' p q).eval w := by
  rw [gap,eval_sub,eval_rootsPoly,eval_rootsPoly,gap,eval_sub,eval_rootsPoly,eval_rootsPoly,
    mul_sub]
  have hh : ∏ _i : Fin m,(X:T)^u=X^(m*u) := by
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm u]
  rw [← hh,← prod_mul_distrib,← prod_mul_distrib]
  congr 1
  · exact prod_congr rfl fun i _ => by rw [line,line,hx,hy];ring
  exact prod_congr rfl fun i _ => by rw [line,line,hx,hz];ring

theorem den_shift {x' y' z' : Fin m → T} {a b : T}
    (hx : ∀ i, x i = a+X^u*x' i) (hy : ∀ i, y i = b+X^u*y' i)
    (hz : ∀ i, z i = b+X^u*z' i) (i : Fin m) :
    den x (delta y z) i = X^(m*u)*den x' (delta y' z') i := by
  have hm : u+(m-1)*u=m*u := by
    rw [add_comm,← Nat.succ_mul,show (m-1).succ=m by have := i.isLt;omega]
  rw [den,den,delta,delta,← hm,pow_add,hx i,hy,hz,add_sub_add_left_eq_sub,← mul_sub]
  have hh (j) : a+X^u*x' i-x j=X^u*(x' i-x' j) := by rw [hx];ring
  simp_rw [hh]
  rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    ← pow_mul,mul_comm u,mul_mul_mul_comm]

end StanleyM3.Many
