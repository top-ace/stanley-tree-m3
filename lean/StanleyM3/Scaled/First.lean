module
public import StanleyM3.Scaled.Translate

/-! Normalize the original residue row under the dilation of the
nodes.  The original error has one factor t, and each nonconstant
term gains at least u further orders. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Scaled
open Polynomial Finset Interpolation
open scoped Classical
variable {F : Type*} [Field F] [CharZero F]
variable {m n c u L w f : ℕ} {i b : Fin m}

variable {A A' E M D η τ y z : Fin m → PowerSeries F}
variable {H Q P : (PowerSeries F)[X]} {a : F}


omit [CharZero F] in
theorem dilation (η D : Fin m → PowerSeries F) (u L : ℕ) :
    (row (fun i => t F^u*η i) (fun i => t F^L*D i)).comp (C (t F^u)*X) =
      C (t F^(L+(m-1)*u))*row η D := by
  rw [row,row,Polynomial.sum_comp,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hh (j) : C (t F^u)*X-C (t F^u*η j)=C (t F^u)*(X-C (η j)) := by
    rw [map_mul,mul_sub]
  simp only [except,mul_comp,C_comp,Polynomial.prod_comp,sub_comp,X_comp,hh,prod_mul_distrib,prod_const,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [map_mul,pow_add,map_mul,Nat.mul_comm (m-1),pow_mul,map_pow C (t F^u) (m-1)]
  ring

omit [CharZero F] in
theorem row_scale (hx : ∀ i,E i-E b=t F^u*η i)
    (hd : ∀ i,A i-A' i=t F^L*D i) (hw : w=L+(m-1)*u+f)
    (hh : row (offset E b) (A-A')=C (t F^w)*H) :
    row η D=C (t F^f)*H.comp (C (t F^u)*X) := by
  have he := congrArg (fun P => P.comp (C (t F^u)*X)) hh
  rw [show offset E b=(fun i => t F^u*η i) from funext hx,
    show A-A'=(fun i => t F^L*D i) from funext hd] at he
  rw [dilation,mul_comp,C_comp,hw,pow_add _ (L+(m-1)*u) f,map_mul,mul_assoc] at he
  exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ t_nonzero)) he

theorem scaled_leading (hH : H.map (red F)=C a) (u : ℕ) :
    (H.comp (C (t F^u)*X)).map (red F)=C a ∧ red F (H.eval 0)=a ∧
    (H.comp (C (t F^u)*X)).map (jet F (u+1))=C (jet F (u+1) (H.eval 0)) := by
  have hz (x) : red F (H.eval x)=a := by rw [← eval_map_apply,hH,eval_C]
  have hl (x) : t F^1 ∣ (H-C (H.eval 0)).eval x := by
    rw [eval_sub,eval_C,pow_one,PowerSeries.X_dvd_iff]
    change red F (_-_) = 0
    rw [map_sub,hz,hz,sub_self]
  refine ⟨by rw [map_comp,hH,C_comp],hz _,?_⟩
  rw [← map_C,← sub_eq_zero,← Polynomial.map_sub,jet_poly_zero]
  apply sample
  intro r
  have ht : t F^u ∣ (C (t F^u)*X).eval (PowerSeries.C r)-0 := by
    rw [eval_mul,eval_C,sub_zero];exact dvd_mul_right _ _
  have hv := variation_bound hl ht
  rw [eval_sub,eval_sub,eval_C,eval_C,sub_sub_sub_cancel_right,Nat.add_comm 1] at hv
  rw [eval_sub,eval_C,eval_comp];exact hv

end StanleyM3.Scaled
