module
public import StanleyM3.Many.Congruence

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

def line (x y : Fin m → T) (a b : T) (i : Fin m) := a*x i+b*y i

def gap (x y z : Fin m → T) (a b : T) :=
  rootsPoly (line x y a b) - rootsPoly (line x z a b)

/-- The two symmetric products agree to order f. At the next n
layers only the term independent of the translated variable remains. -/
structure Projective (x y z : Fin m → T) (f n : ℕ) : Prop where
  low : ∀ a b w : T, Van f ((gap x y z a b).eval w)
  stable : ∀ a b w w' : T, Van (f+n) ((gap x y z a b).eval w-(gap x y z a b).eval w')

theorem gap_eval (x y z : Fin m → T) (a b w : T) :
    (gap x y z a b).eval w = spread 0 0 x y z w (-a) (-b) := by
  rw [gap,eval_sub,eval_rootsPoly,eval_rootsPoly]
  simp only [line,spread,pencil,Pi.zero_apply,add_zero,
    neg_mul,sub_eq_add_neg,neg_add,add_assoc]

variable (p : Projective x y z f n)
include p

theorem Projective.all (a b : T) (k : ℕ) :
    Van f (power (line x y a b) k-power (line x z a b) k) := by
  apply power_low
  intro j _
  exact elem_low (fun i _ => sampled (p.low a b) _)

theorem Projective.early (a b : T) (hk : k<m) :
    Van (f+n) (elem (line x y a b) k-elem (line x z a b) k) := by
  let F := gap x y z a b
  have h : ∀ w, Van (f+n) ((F-C (F.eval 0)).eval w) := fun w => by
    rw [eval_sub,eval_C]; exact p.stable a b w 0
  apply elem_low
  intro j hj
  have hv := sampled h (m-j)
  rw [coeff_sub,coeff_C,ite_eq_right (by omega),sub_zero] at hv
  exact hv

theorem Projective.lower (a b : T) (hk : k<m) :
    Van (f+n) (power (line x y a b) k-power (line x z a b) k) :=
  power_low (fun _ hj => p.early a b (hj.trans_lt hk))

theorem Projective.front (a b : T) (hm : 0<m) :
    Van (f+n) ((power (line x y a b) m-power (line x z a b) m) +
      m * (gap x y z a b).eval w) := by
  have he := newton_error hm (fun _ => p.early a b) (fun _ => p.lower a b)
  have hv := p.stable a b w 0
  let F := gap x y z a b
  have h₀ : F.eval 0=(-1)^m*(elem (line x y a b) m-elem (line x z a b) m) := by
    unfold F gap
    rw [← coeff_zero_eq_eval_zero,coeff_sub,rootsPoly_coeff _ (Nat.zero_le _),
      rootsPoly_coeff _ (Nat.zero_le _),tsub_zero,← mul_sub]
  change Van _ ((gap x y z a b).eval w - F.eval 0) at hv
  rw [h₀] at hv
  convert he.add (hv.left m) using 1
  rw [pow_succ];ring

end StanleyM3.Many
