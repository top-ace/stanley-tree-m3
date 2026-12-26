module
public import StanleyM3.Scaled.First

/-! The weights on the scaled nodes need not be integral individually.
Clear their common Laurent denominator before comparing the first
two rows, and apply the truncated interpolation lemma. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Scaled
open Polynomial Finset Interpolation
open scoped Classical
variable {F : Type*} [Field F] [CharZero F]
variable {m n c u L w f : ℕ} {i b : Fin m}

variable {A A' E M D η τ y z : Fin m → PowerSeries F}
variable {H Q P : (PowerSeries F)[X]} {a : F}


def weights (D : Fin m → PowerSeries F) (f : ℕ) (i : Fin m) :=
  (inc F (t F^f))⁻¹*inc F (D i)

omit [CharZero F] in
theorem cancel_weight (D : Fin m → PowerSeries F) (f : ℕ) (i) :
    inc F (t F^f)*weights D f i=inc F (D i) := by
  rw [weights,← mul_assoc,mul_inv_cancel₀,one_mul]
  rw [map_pow];exact pow_ne_zero _ t_inc_nonzero

omit [CharZero F] in
theorem first_map (hh : row η D=C (t F^f)*H) :
    row (fun i => inc F (η i)) (weights D f) = H.map (inc F) := by
  apply mul_left_cancel₀ (C_ne_zero.mpr
    (show inc F (t F^f)≠0 by rw [map_pow];exact pow_ne_zero _ t_inc_nonzero))
  rw [← map_C,← Polynomial.map_mul,← hh,map_C]
  simp only [row,except,Polynomial.map_sum,Polynomial.map_prod,Polynomial.map_mul,
    Polynomial.map_sub,map_X,map_C,mul_sum,← mul_assoc,← map_mul,cancel_weight]

omit [CharZero F] in
theorem second_map (hh : variation η D τ=C (t F^f)*Q) :
    variation (fun i => inc F (η i)) (weights D f) (fun i => inc F (τ i))=Q.map (inc F) := by
  apply mul_left_cancel₀ (C_ne_zero.mpr
    (show inc F (t F^f)≠0 by rw [map_pow];exact pow_ne_zero _ t_inc_nonzero))
  rw [← map_C,← Polynomial.map_mul,← hh,map_C]
  rw [variation,variation,Polynomial.map_neg]
  have hm (r s : (LaurentSeries F)[X]) : r*(-s) = -(r*s) := by ring
  rw [hm,neg_inj,mul_sum,Polynomial.map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← map_mul,cancel_weight]
  simp only [skipTwo,Polynomial.map_sum,Polynomial.map_prod,Polynomial.map_mul,
    Polynomial.map_sub,map_X,map_C]

def Affine (η τ : Fin m → PowerSeries F) (n : ℕ) :=
  ∃ (r : PowerSeries F) (P : (PowerSeries F)[X]),
    (C r*X+C (t F^n)*P).natDegree<m ∧
    ∀ i,(C r*X+C (t F^n)*P).eval (η i)=τ i

theorem interpolate (hc : 0<c) (hx : Function.Injective η) (hx₀ : η b=0)
    (hτ : τ b=0) (hm : ∀ i,τ i+τ i=y i+z i)
    (ha : a≠0) (hH : H.map (red F)=C a)
    (hd : row η (y-z)=C (t F^f)*H.comp (C (t F^u)*X))
    (hp : Projective η y z f (u+c)) : Affine η τ (u+1) := by
  have ⟨he,hz,hh⟩ := scaled_leading hH u
  obtain ⟨Q,hQ,hv⟩ := second hp hm
  obtain ⟨r,P,hr,hP⟩ := affine_jet (Nat.succ_pos u) hx hx₀ hτ he ha
    (first_map hd) (second_map hQ) (hz.trans_ne ha) hh
    (fun j hj => (pow_dvd_pow _ (by omega : u+1≤u+c)).trans (hv j hj))
  exact ⟨r,P,hr,fun i => by rw [eval_add,eval_mul,eval_mul,eval_X,eval_C,eval_C,hP i]⟩

end StanleyM3.Scaled
