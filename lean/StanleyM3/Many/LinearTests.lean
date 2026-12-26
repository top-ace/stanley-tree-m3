module
public import StanleyM3.Many.Immediate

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

def expression (E B B' : Fin m → T) (k : ℕ) :=
  ∑ i, ((X*C (E i) + C (B i))^(k+1) - (X*C (E i) + C (B' i))^(k+1))

theorem expression_coeff (E B B' : Fin m → T) (k : ℕ) :
    (expression E B B' k).coeff k = (k+1).choose k * moments E (delta B B') k := by
  rw [expression,finsetSum_coeff,moments,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_sub,linear_coeff _ _ (by omega),linear_coeff _ _ (by omega),
    Nat.add_sub_cancel_left,pow_one,pow_one,delta]
  ring

theorem expression_test {A A' E : Fin m → T}
    (h : ∀ w a, Van n ((gap E A A' a 1).eval w)) (k : ℕ) :
    Van n (moments E (delta A A') k) := by
  have hv (a : T) : Van n ((expression E A A' k).eval a) := by
    have hh : Van n (power (line E A a 1) (k+1)-power (line E A' a 1) (k+1)) :=
      power_low fun _ _ => elem_low (fun _ _ => sampled (F:=gap E A A' a 1) (fun w => h w a) _)
    simpa only [power,line,one_mul,expression,eval_finsetSum,eval_sub,eval_pow,eval_add,eval_mul,
      eval_C,eval_X,sum_sub_distrib] using hh
  have ht := sampled hv k
  rw [expression_coeff] at ht
  exact ht.nat (Nat.choose_pos (by omega))

def times (k : ℕ) (Y : Fin m → T) (i : Fin m) := X^k * Y i

theorem extract_linear (h : ∀ w a, Van n ((gap (times c E) (times g B) (times g B') a 1).eval w))
    (k : ℕ) (hk : g+c*k+u ≤ n) : Van u (moments E (delta B B') k) := by
  have hv := (expression_test h k).down hk
  apply Van.unscale (k:=g+c*k)
  convert hv using 1
  rw [moments,moments,mul_sum,pow_add]
  refine sum_congr rfl fun i _ => ?_
  simp only [delta,times,mul_pow,← pow_mul]
  ring


theorem main_power (A A' E B B' : Fin m → T) (w z : T) :
    (gap (times c E) (times 0 A) (times 0 A') z 1).eval w =
      (-1)^m * spread A A' E B B' (-w) (X^c*z) 0 := by
  rw [gap,eval_sub,eval_rootsPoly,eval_rootsPoly,spread,pencil,pencil,mul_sub,
    show (-1:T)^m=∏ _ : Fin m,(-1:T) by simp,← prod_mul_distrib,← prod_mul_distrib]
  congr 1 <;> refine prod_congr rfl fun i _ => ?_ <;> rw [line,times,times] <;> ring

theorem new_power (E B B' : Fin m → T) (w z : T) :
    (gap (times c E) (times g B) (times g B') z 1).eval w =
      (-1)^m * spread 0 0 E B B' (-w) (X^c*z) (X^g*1) := by
  rw [gap,eval_sub,eval_rootsPoly,eval_rootsPoly,spread,pencil,pencil,mul_sub,
    show (-1:T)^m=∏ _ : Fin m,(-1:T) by simp,← prod_mul_distrib,← prod_mul_distrib]
  congr 1 <;> refine prod_congr rfl fun i _ => ?_ <;> rw [line,times,times,Pi.zero_apply] <;> ring

theorem high_marks (h : ∀ w z v : T, Van n (spread A A' E B B' w (X^c*z) (X^g*v)))
    (w z v : T) : Van n (spread 0 0 E B B' w (X^c*z) (X^g*v)) := by
  let F := rayProd A E B w (X^c*z) (X^g*v) - rayProd A' E B' w (X^c*z) (X^g*v)
  have hv : ∀ t, Van n (F.eval t) := by
    intro t
    unfold F
    rw [eval_sub,eval_ray,eval_ray,mul_left_comm t (X^c),mul_left_comm t (X^g)]
    exact h _ _ _
  simpa only [F,coeff_sub,coeff_ray,spread] using sampled hv m

end StanleyM3.Many
