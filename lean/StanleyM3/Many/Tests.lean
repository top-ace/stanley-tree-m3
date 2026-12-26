module
public import StanleyM3.Many.Projection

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

def moments (x d : Fin m → T) (k : ℕ) := ∑ i, d i * (x i)^k

def polyPower (x y z : Fin m → T) (k : ℕ) : T[X] :=
  ∑ i, ((X*C (y i) + C (x i))^k - (X*C (z i) + C (x i))^k)

def jump (y z : Fin m → T) (l : ℕ) (i : Fin m) := y i ^ l-z i ^ l

theorem poly_eval (x y z : Fin m → T) (k : ℕ) (b : T) :
    (polyPower x y z k).eval b = power (line x y 1 b) k-power (line x z 1 b) k := by
  simp only [polyPower,eval_finsetSum,eval_sub,eval_pow,eval_add,eval_mul,eval_C,eval_X,
    line,power,one_mul,add_comm (b*_ : T),sum_sub_distrib]

theorem linear_coeff (p q : T) (h : r ≤ k) :
    ((X*C q+C p)^k).coeff r = k.choose r * (q^r*p^(k-r)) := by
  rw [add_pow,finsetSum_coeff,sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · rw [mul_pow,mul_assoc,mul_assoc,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self]
    rw [← constantCoeff_apply,map_mul,map_pow,map_mul,map_pow,map_natCast]
    simp only [constantCoeff_apply,coeff_C_zero]
    ring
  intro j _ hj
  rw [mul_pow,mul_assoc,mul_assoc,← map_pow,← map_pow,← map_natCast C,
    ← map_mul,← map_mul,mul_comm,coeff_C_mul_X_pow,ite_eq_right (Ne.symm hj)]

theorem poly_coeff (x y z : Fin m → T) (h : r ≤ k) :
    (polyPower x y z k).coeff r = k.choose r * moments x (jump y z r) (k-r) := by
  rw [polyPower,finsetSum_coeff,moments,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_sub,linear_coeff _ _ h,linear_coeff _ _ h,jump,sub_mul,mul_sub]

structure Tests (x d : Fin m → T) (f n r : ℕ) : Prop where
  all : ∀ k, Van f (moments x d k)
  low : ∀ k, k+r<m → Van (f+n) (moments x d k)

theorem Projective.tests (p : Projective x y z f n) (r : ℕ) :
    Tests x (jump y z r) f n r := by
  constructor
  · intro k
    have hh := sampled (F:=polyPower x y z (k+r)) (n:=f) (fun b => by
      rw [poly_eval]; exact p.all ..) r
    rw [poly_coeff _ _ _ (by omega),Nat.add_sub_cancel] at hh
    exact hh.nat (Nat.choose_pos (by omega))
  intro k hk
  have hh := sampled (F:=polyPower x y z (k+r)) (n:=f+n) (fun b => by
    rw [poly_eval]; exact p.lower _ _ hk) r
  rw [poly_coeff _ _ _ (by omega),Nat.add_sub_cancel] at hh
  exact hh.nat (Nat.choose_pos (by omega))

end StanleyM3.Many
