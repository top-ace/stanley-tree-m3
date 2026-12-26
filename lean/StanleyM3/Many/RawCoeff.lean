module
public import StanleyM3.Many.RawBand

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

def opening (A A' E B B' : Fin m → T) (a b : T) :=
  lifted A (line E B a b) - lifted A' (line E B' a b)

theorem opening_eval (A A' E B B' : Fin m → T) (a b t : T) :
    (opening A A' E B B' a b).eval t = spread A A' E B B' 0 (t*a) (t*b) := by
  rw [opening,eval_sub,lifted_eval,lifted_eval,spread,pencil,pencil]
  congr 1 <;> exact prod_congr rfl (fun i _ => by rw [line];ring)

theorem resample {F : T[X]} (h : ∀ t : T, Van n (F.eval (X^r*t)))
    (hk : r*k+u≤n) : Van u (F.coeff k) := by
  have hv := sampled (F:=F.comp (C (X^r)*X)) (n:=n) (fun t => by
    rw [eval_comp,eval_mul,eval_C,eval_X];exact h _) k
  rw [comp_C_mul_X_coeff,← pow_mul,mul_comm] at hv
  exact (hv.down hk).unscale

open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}
variable (q : Chart a m s r b l h v x y)
include q

theorem Chart.raw_coeff (τ : ℕ → ℚ)
    (hh : ∀ z : T, Van n (fullAt τ r b x y 0 z 0))
    (hm : (m-1)*r+n ≤ (m-1)*a+s+1+u) (p v' : T) (hv : Van u v') (hk : k<m) :
    Van n ((opening (Arow τ x) (Arow τ y) (Erow τ r x) (Erow τ b x)
      (Erow τ b y) p v').coeff k) := by
  let H := opening (Arow τ x) (Arow τ y) (Erow τ r x) (Erow τ b x) (Erow τ b y) p
  have h₁ : Van n ((H 0).coeff k) := sampled (fun t => by
    unfold H
    rw [opening_eval,mul_zero];exact hh _) k
  have h₂ : Van n ((H v'-H 0).coeff k) := by
    apply resample (n:=(m-1)*a+s+1+u) (r:=r)
    · intro t
      unfold H
      rw [eval_sub,opening_eval,opening_eval,mul_zero,mul_assoc,mul_assoc (X^r) t v']
      exact q.change _ _ _ (hv.left _)
    rw [mul_comm]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right r (by omega : k≤m-1)) n).trans hm
  rw [coeff_sub] at h₂
  simpa only [sub_add_cancel,H] using h₂.add h₁

end StanleyM3.Many
