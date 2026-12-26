module
public import StanleyM3.Many.Congruence
public import StanleyM3.Moments.Labels

/-! All integral polynomials in the scaled labels pass the weighted
moment test.  A polynomial in the unscaled labels can be added at
order n so long as its degree is at most n/u. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Restore
open Polynomial Finset Many
open scoped Classical
variable {m n u r s : ℕ} {L Z J : Fin m → T} {γ : Fin m → ℚ} {Q U : T}


def label (u : ℕ) (x : ℚ) : T := X^u*C x

theorem label_term (u : ℕ) (x : ℚ) : Term u (label u x) x := by
  have he := (Term.zero (C x)).scale u
  rwa [add_zero,coeff_C_zero] at he

theorem weighted (hJ : ∀ i, Van s (J i))
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0) (u : ℕ) (P : T[X]) :
    Van (s+(m-1)*u) (∑ i, J i * P.eval (label u (γ i))) := by
  simp only [eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  apply Van.sum
  intro j _
  by_cases hj : j+1<m
  · have he (i) : J i * (P.coeff j * label u (γ i)^j) =
        P.coeff j * X^(u*j) * (J i*C (γ i)^j) := by
      rw [label,mul_pow,← pow_mul];ring
    simp only [he,← mul_sum,hα _ hj,mul_zero]
    exact Van.zero _
  apply Van.sum
  intro i _
  have ht := (hJ i).scale_right (j*u)
  apply Van.down _ (Nat.add_le_add_left (Nat.mul_le_mul_right u (by omega : m-1 ≤ j)) s)
  rw [label,mul_pow,← pow_mul,Nat.mul_comm u j,
    show J i*(P.coeff j*(X^(j*u)*C (γ i)^j)) = J i*X^(j*u)*(P.coeff j*C (γ i)^j) by ring]
  exact ht.right _

def lift (u n : ℕ) (R : T) : T[X] :=
  ∑ j ∈ range (R.natDegree+1), C (X^(n-j*u)*C (R.coeff j)) * X^j

theorem eval_lift (hu : 0<u) {R : T} (hd : R.natDegree ≤ n/u) (x : ℚ) :
    (lift u n R).eval (label u x) = X^n*C (R.eval x) := by
  rw [lift,eval_finsetSum,eval_eq_sum_range,map_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hb : j*u ≤ n := (Nat.le_div_iff_mul_le hu).mp
    ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hd)
  rw [eval_mul,eval_C,eval_pow,eval_X,label,mul_pow,← pow_mul,Nat.mul_comm u j,
    mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel hb,map_mul,map_pow]

theorem weights (hγ : Function.Injective γ)
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0) (hj : ∃ i,(J i).coeff s ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ i, (J i).coeff s = c * Moments.alpha γ i := by
  have hh (r : ℕ) (hr : r+0+1<m) : ∑ i,(J i).coeff s*γ i^r=0 := by
    have h := congrArg (fun A : T => A.coeff s) (hα r hr)
    simpa only [finsetSum_coeff,← map_pow,coeff_mul_C,coeff_zero] using h
  obtain ⟨P,hP,hv⟩ := (Moments.low_moments_iff (d:=0) hγ (fun i => (J i).coeff s)).mp hh
  have he (i) : (J i).coeff s=P.coeff 0*Moments.alpha γ i := by
    rw [hv i,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP),eval_C,coeff_C_zero,mul_comm]
  obtain ⟨i,hi⟩ := hj
  exact ⟨P.coeff 0,left_ne_zero_of_mul ((he i).symm.trans_ne hi),he⟩

end StanleyM3.GeoRows.Restore
