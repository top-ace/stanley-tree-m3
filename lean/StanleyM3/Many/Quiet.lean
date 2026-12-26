module
public import StanleyM3.Many.Fan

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

theorem Grid.leading_moment (i : Fin m) (b : ℚ) :
    Term f ((polyPower x y z m).eval (C b))
      ((m:ℚ)*(lead x y z f*(fanPoly (slope x y z ρ) i).eval b)) := by
  have hh := q.front 1 (C b) (by have := q.size;omega) (w:=line x y 1 (C b) i)
  rw [← poly_eval,← neg_eq_iff_eq_neg.mpr (row_eq x y z 1 (C b) i),mul_neg,← sub_eq_add_neg] at hh
  have hr := (Term.zero (m:T)).mul (q.row_lead 1 (C b) i)
  rw [zero_add,← constantCoeff_apply,map_natCast,show (1:T).coeff 0=1 by simp,coeff_C_zero,
    ← fan_eval] at hr
  exact hr.replace (hh.down (by have := q.pos;omega))

theorem Grid.fan_coeff (i : Fin m) (hk : k≤m)
    (hv : Van (f+1) (moments x (jump y z k) (m-k))) :
    (fanPoly (slope x y z ρ) i).coeff k=0 := by
  let P := C ((m:ℚ)*lead x y z f)*fanPoly (slope x y z ρ) i
  let F := polyPower x y z m - C (X^f)*P.map C
  have hh : ∀ b : ℚ, Van (f+1) (F.eval (C b)) := by
    intro b
    unfold F
    rw [eval_sub,eval_mul,eval_C,eval_map_apply]
    have ht := q.leading_moment i b
    apply (ht.low.sub ((Van.bottom (C (P.eval b))).scale f |>.down (by omega))).step
    rw [coeff_sub,ht.coeff,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_C_zero]
    unfold P
    rw [eval_mul,eval_C];ring
  have h := (C_dvd_iff_dvd_coeff _ _).mp (sample hh) k
  have hc := X_pow_dvd_iff.mp h f (Nat.lt_succ_self _)
  unfold F at hc
  rw [coeff_sub,poly_coeff _ _ _ hk,coeff_C_mul,coeff_map,coeff_sub,
    (hv.left (m.choose k)).at_zero (by omega : f<f+1),
    coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_C_zero,zero_sub,neg_eq_zero] at hc
  unfold P at hc
  rw [coeff_C_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero
    (Nat.cast_ne_zero.mpr (by have := q.size;omega)) q.initial)


omit q in
theorem Rigid.square_zero (p : Rigid x y z ρ f n) :
    Van (f+1) (moments x (jump y z 2) (m-2)) := by
  refine ((p.tests 2).all _).step ?_
  have he : jump y z 2=fun i => delta y z i*mid y z i := by
    funext i;rw [jump,delta,mid];ring
  obtain ⟨i,j,hij⟩ := p.different
  have h : i ≠ j := by rintro rfl; exact hij rfl
  have hv := p.mean h
  rw [p.antisymm h,add_neg_cancel,meanRate,eq_div_iff p.initial,zero_mul] at hv
  rw [he];exact hv.symm

omit q in
theorem Rigid.still (p : Rigid x y z ρ f n) (hy : ∀ i, value y i=0) (h : i ≠ j) :
    slope x y z ρ i j=0 := by
  have := p.size
  exact fan_zero (p.fan_coeff i (by omega : 2≤m) p.square_zero)
    (p.fan_coeff i (by omega : 3≤m) (p.cubic_zero hy)) h

theorem Grid.constant (h₀ : ∀ i, value (delta y z) i=0) :
    ∃ c, ∀ i j, i ≠ j → slope x y z ρ i j=c := by
  obtain ⟨α,β,hc,hs⟩ := q.center
  have p : Rigid x (trim x y α β) (trim x z α β) ρ f n :=
    ⟨q.shear α β,hc,fun {i j} => hs i j⟩
  have hy (i) : value (trim x y α β) i = 0 := by
    have hv := h₀ i
    rw [← trim_delta x y z α β,show value (delta (trim x y α β) (trim x z α β)) i =
      value (trim x y α β) i - value (trim x z α β) i from coeff_sub ..,p.negative] at hv
    linarith
  refine ⟨α,fun i j h => ?_⟩
  have hh := p.still hy h
  rw [q.trim_slope h] at hh
  exact sub_eq_zero.mp hh

end StanleyM3.Many
