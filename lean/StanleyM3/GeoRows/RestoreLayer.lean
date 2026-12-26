module
public import StanleyM3.GeoRows.RestoreBasis

/-! Compare a branch with its current approximation.  The first
possible error in the (r+1)st power is the linear term in the error.
The simultaneous change of the factor Z costs at least u more. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Restore
open Polynomial Finset Many
open scoped Classical
variable {m n u r s : ℕ} {L Z J : Fin m → T} {γ : Fin m → ℚ} {Q U : T}

variable {A B D G : T} {v : ℚ}

theorem power_term (ha : Term u A v) (r : ℕ) : Term (r*u) (A^r) (v^r) := by
  induction r with
  | zero => simp only [pow_zero,zero_mul];exact ⟨.bottom _,by simp⟩
  | succ r ih => rw [Nat.succ_mul,pow_succ,pow_succ];exact ih.mul ha

theorem diff_term (ha : Term u A v) (hb : Term u B v) (h : Van n (A-B)) (r : ℕ) :
    Term (r*u+n) (A^(r+1)-B^(r+1)) (((r+1 : ℕ) : ℚ)*v^r*(A-B).coeff n) := by
  induction r with
  | zero => simpa using h.term
  | succ r ih =>
    have hh := ih.mul ha
    rw [add_right_comm,← Nat.succ_mul] at hh
    have he := hh.add ((power_term hb (r+1)).mul h.term)
    convert he using 1
    · ring
    push_cast
    ring

theorem row_edge (hu : 0<u) (hn : u<n) (hQ : Q.coeff 0 = 0)
    (ha : Term u A v) (h : Van n (A-B)) (hD : Van s D) (U G : T) (r : ℕ) :
    ((U+A-Q*G)*D*A^(r+1)-D*((U+B-Q*G)*B^(r+1))).coeff (s+(r*u+n)) =
      U.coeff 0 * ((r+1 : ℕ) : ℚ) * (D.coeff s * (A-B).coeff n * v^r) := by
  have hb := ha.replace (h.symm.down hn)
  have hz : Term 0 (U+A-Q*G) (U.coeff 0) := by
    refine ⟨.bottom _,?_⟩
    rw [coeff_sub,coeff_add,ha.low.at_zero hu,add_zero]
    simp only [← constantCoeff_apply,map_mul]
    rw [show constantCoeff Q=0 from hQ,zero_mul,sub_zero]
  have he := (hD.term.mul hz).mul (diff_term ha hb h r)
  rw [Nat.add_zero] at he
  have hh := (hD.mul h).mul (power_term hb (r+1)).low
  have hl : s+(r*u+n)<s+n+(r+1)*u := by rw [Nat.succ_mul];omega
  rw [show (U+A-Q*G)*D*A^(r+1)-D*((U+B-Q*G)*B^(r+1)) =
      D*(U+A-Q*G)*(A^(r+1)-B^(r+1)) + D*(A-B)*B^(r+1) by ring,
    coeff_add,he.coeff,hh.at_zero hl,add_zero]
  ring

theorem moment_bound (hu : 0<u) (hr : r+n/u+1<m) : r*u+n < (m-1)*u := by
  have he := (Nat.div_lt_iff_lt_mul hu).mp (by omega : n/u < m-1-r)
  have hh : (m-1-r)*u+r*u=(m-1)*u := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.le_sub_one_of_lt
      ((Nat.le_add_right r (n/u)).trans_lt (Nat.lt_of_succ_lt hr)))]
  omega

theorem layer_moment (hu : 0<u) (hn : u<n) (hQ : Q.coeff 0=0)
    (hL : ∀ i, Van u (L i) ∧ (L i).coeff u=γ i)
    (hZ : ∀ i, Z i=U+L i-Q*(X^u*C (γ i))) (hJ : ∀ i, Van s (J i))
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0)
    (hM : ∀ r, r+1<m → Van (s+(m-1)*u+1) (∑ i,Z i*J i*L i^r))
    (hU : U.coeff 0≠0) {P : T[X]} (hP : ∀ i, Van n (L i-P.eval (label u (γ i))))
    (hr : r+n/u+1<m) :
    ∑ i,(J i).coeff s*(L i-P.eval (label u (γ i))).coeff n*γ i^r = 0 := by
  have hd := (Nat.le_div_iff_mul_le hu).mpr
    (by rw [one_mul];exact hn.le : 1*u≤n)
  let F : T[X] := (C U+P-C Q*X)*P^(r+1)
  have hm := ((hM (r+1) (by omega)).down (Nat.le_succ _)).sub (weighted hJ hα u F)
  have hv := hm.at_zero (Nat.add_lt_add_left (moment_bound hu hr) s)
  rw [← sum_sub_distrib,finsetSum_coeff] at hv
  apply mul_left_cancel₀ (mul_ne_zero hU
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r) : ((r+1 : ℕ) : ℚ)≠0))
  rw [mul_zero,mul_sum,← hv]
  refine sum_congr rfl fun i _ => ?_
  simp only [F,eval_mul,eval_sub,eval_add,eval_C,eval_X,eval_pow,hZ i]
  exact (row_edge hu hn hQ ⟨(hL i).1,(hL i).2⟩ (hP i) (hJ i) U (label u (γ i)) r).symm

end StanleyM3.GeoRows.Restore
