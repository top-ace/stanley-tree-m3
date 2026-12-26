module
public import StanleyM3.Cross.Layers

/-! The difference within one fibre has no term of either of its
two highest possible degrees. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open Pairing (shift)
variable {ι : Type} {S : Finset ι} {A B : ι → R} {H n : ℕ}

theorem shifted_degree (A : ι → R) (S : Finset ι) (H : ℕ) :
    (shiftedProd H A S).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [shiftedProd]
  | @insert i S hi ih =>
    unfold shiftedProd at *
    rw [prod_insert hi,card_insert_of_notMem hi,add_comm S.card]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (by simp))) ih)

theorem shifted_top (A : ι → R) (S : Finset ι) (H : ℕ) :
    (shiftedProd H A S).coeff S.card = shift H ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [shiftedProd]
  | @insert i S hi ih =>
    rw [show shiftedProd H A (insert i S) =
      (C (A i)+X*C (shift H))*shiftedProd H A S by rw [shiftedProd,prod_insert hi];rfl,
      card_insert_of_notMem hi,add_mul,coeff_add,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (shifted_degree A S H)),
      mul_zero,zero_add,mul_assoc,coeff_X_mul,coeff_C_mul,ih,pow_succ']

theorem shifted_next (A : ι → R) (H : ℕ) (hs : S.Nonempty) :
    (shiftedProd H A S).coeff (S.card-1) = (∑ i ∈ S,A i)*shift H^(S.card-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert i S hi ih =>
    rw [show shiftedProd H A (insert i S) =
      (C (A i)+X*C (shift H))*shiftedProd H A S by rw [shiftedProd,prod_insert hi];rfl,
      card_insert_of_notMem hi,Nat.add_sub_cancel,add_mul,coeff_add,coeff_C_mul,shifted_top,
      mul_assoc,sum_insert hi]
    by_cases h : S.Nonempty
    · have he := card_pos.mpr h
      have h₀ : (X*(C (shift H)*shiftedProd H A S)).coeff S.card =
          shift H * (shiftedProd H A S).coeff (S.card-1) := by
        conv_lhs => rw [← Nat.sub_add_cancel he,coeff_X_mul,coeff_C_mul]
      rw [h₀,ih h,add_mul,← mul_assoc (shift H),mul_comm (shift H) (∑ i ∈ S,A i),
        mul_assoc,← pow_succ',Nat.sub_add_cancel he]
    have h' := not_nonempty_iff_eq_empty.mp h
    simp [h']

theorem fibre_degree (H n : ℕ) (hs : 2 ≤ S.card)
    (he : ∑ i ∈ S,A i = ∑ i ∈ S,B i) :
    (Pairing.focus n (shiftedProd H A S - shiftedProd H B S)).natDegree+1 < S.card := by
  have hd : (Pairing.focus n (shiftedProd H A S - shiftedProd H B S)).natDegree ≤ S.card-2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have hz : (shiftedProd H A S - shiftedProd H B S).coeff j = 0 := by
      rw [coeff_sub]
      by_cases hh : S.card < j
      · rw [coeff_eq_zero_of_natDegree_lt ((shifted_degree ..).trans_lt hh),
          coeff_eq_zero_of_natDegree_lt ((shifted_degree ..).trans_lt hh),sub_self]
      by_cases h₁ : S.card=j
      · rw [← h₁,shifted_top,shifted_top,sub_self]
      have hp := card_pos.mp (show 0<S.card by omega)
      rw [show j=S.card-1 by omega,shifted_next _ _ hp,shifted_next _ _ hp,he,sub_self]
    rw [Pairing.focus_coeff,hz]
    simp [layer]
  omega

theorem shifted_layer (H : ℕ) {b : R} (hs : ∀ i ∈ S, Pairing.WeightAt (A i) H (-b)) :
    OnLayer (shiftedProd H A S) (S.card*H) ((X*C (shift H)-C b)^S.card) := by
  have he (i) (hi : i ∈ S) :
      OnLayer (C (A i)+X*C (shift H)) H (X*C (shift H)-C b) := by
    intro q
    rw [eval_add,eval_C,eval_mul,eval_X,eval_C,eval_sub,eval_mul,eval_X,eval_C,eval_C,
      sub_eq_add_neg,add_comm _ (-b)]
    have hv := (Pairing.weight_pure (Pairing.pure_scalar q)).mul
      (Pairing.weight_pure (Pairing.shift_pure H))
    rw [zero_add] at hv
    exact (hs i hi).add hv
  simpa only [shiftedProd,sum_const,prod_const,smul_eq_mul] using
    on_prod (r:=fun _ => H) (u:=fun _ => (X*C (shift H)-C b))
      (f:=fun i => C (A i)+X*C (shift H)) he

end StanleyM3.Cross
