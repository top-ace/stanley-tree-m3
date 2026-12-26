module
public import StanleyM3.GeoRows.RigidAffine

/-! A nonzero diagonal charge places the approximation beyond the
degree of the final frame.  The common unit can then be canceled
and the approximate affine column becomes exact. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Rigidity
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L x V D : Fin m → T} {b i j : Fin m}
variable {P Q U F H : T} {γ : Fin m → ℚ}


theorem exact_column (b : Fin m)
    (hf : ∃ (U : T) (R : Fin m → T), U.coeff 0≠0 ∧
      (∀ i,(R i).natDegree<d) ∧ ∀ i,Z i=U*R i)
    (ht : ∃ t, γ t≠0) (hv : ∀ i, Van d ((Z i-Z b)-P*C (γ i))) :
    ∃ Q : T, ∀ i j,Z i-Z j=Q*C (γ i-γ j) := by
  obtain ⟨U,R,hu,hd,he⟩ := hf
  obtain ⟨t,ht⟩ := ht
  have hz (i) : (Z i-Z b)*C (γ t)=(Z t-Z b)*C (γ i) := by
    have hh := ((hv i).right (C (γ t))).sub ((hv t).right (C (γ i)))
    have hy : Van d (U*((R i-R b)*C (γ t)-(R t-R b)*C (γ i))) := by
      convert hh using 1
      rw [he,he,he];ring
    have bound (j : Fin m) (c : ℚ) : ((R j-R b)*C c).natDegree<d :=
      (natDegree_mul_C_le ..).trans_lt ((natDegree_sub_le ..).trans_lt (max_lt (hd j) (hd b)))
    have hc := sub_eq_zero.mp ((hy.cancel_unit hu).kill ((natDegree_sub_le ..).trans_lt
      (max_lt (bound _ _) (bound _ _))))
    rw [he,he,he,← mul_sub,← mul_sub,mul_assoc,mul_assoc,hc]
  refine ⟨(Z t-Z b)*C (γ t)⁻¹,fun i j => ?_⟩
  apply mul_right_cancel₀ (C_ne_zero.mpr ht)
  rw [map_sub,mul_right_comm _ (_-_),mul_assoc _ (C (γ t)⁻¹),← map_mul,inv_mul_cancel₀ ht,
    map_one,mul_one,mul_sub,← hz i,← hz j,← sub_mul,sub_sub_sub_cancel_right]

variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem straight (hc : constantAt A k) (i j : Fin m) : E i-E j=Z i-Z j := by
  rw [q.marked,hc i j,sub_self,map_zero,mul_zero,add_zero]

theorem only_product (h0 : ∀ i,charge A A' k e i=0) :
    delta B B' = fun i => Z i*J i := by
  funext i
  rw [delta,q.newmark,show (A i-A' i).coeff (k+e)=0 from h0 i,map_zero,mul_zero,add_zero]

theorem charge_needed (hc : constantAt A k) : ∃ i,(A i-A' i).coeff (k+e)≠0 := by
  by_contra! h0
  obtain ⟨b,_,_⟩ := q.achieved
  apply triangle (by have := q.size;omega) (shifted_test q.regularV b)
    (shifted_edge q.regularV q.headV b)
    (F:=1) (H:=1) (U:=Z b) (by simp) (by simp) (initial_sum q)
  intro r _
  rw [only_product q h0,one_mul,one_mul]
  simp only [moments,mul_sum,← sum_sub_distrib]
  apply Van.sum
  intro i _
  rw [straight q hc,pow_succ]
  convert Van.zero (W+1) using 1
  ring

theorem all_low (hc : constantAt A k) : ∀ i j,Van (k+e) (A i-A j) := by
  by_contra hl
  obtain ⟨_,_,hh⟩ := q.earlier hc hl
  exact affine q (fun i j => (straight q hc i j).trans (hh i j)) hh

theorem track_no_charge (b : Fin m) {α : ℚ}
    (ht : ∃ t, γ t≠0)
    (hc : ∀ i,(A i).coeff k-(A b).coeff k=α*γ i)
    (hv : ∀ i, Van (u+e) ((E i-E b)-X^u*C (γ i)*F)) :
    ∀ i,charge A A' k e i=0 := by
  intro j
  by_contra hj
  have hu := q.wide
  have hk := q.base
  have hh : d≤u+e := by
    by_contra! hd
    exact hj ((q.extra j).at_zero (by omega))
  have hz (i) : Van d ((Z i-Z b)-(X^u*F-X^k*C α)*C (γ i)) := by
    convert (hv i).down hh using 1
    rw [q.marked,hc,map_mul];ring
  obtain ⟨Q,hQ⟩ := exact_column b q.commonFactor ht hz
  apply affine q (P:=Q+X^k*C α) _ hQ
  intro i t
  have he : (A i).coeff k-(A t).coeff k=α*(γ i-γ t) := by
    linear_combination hc i - hc t
  rw [q.marked,he,hQ,map_mul,add_mul,mul_assoc]

end StanleyM3.GeoRows.Rigidity
