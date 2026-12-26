module
public import StanleyM3.Cross.Residue

/-! Clear the common homogeneous multiplier of X before applying the
characteristic-zero polar-parts criterion. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open Pairing (shift)
variable {S : Finset R} {A : R → R[X]} {v : R} {n : R → ℕ} {H : ℕ}

def straighten (H : ℕ) : R[X] →+* FieldR[X] :=
  (compRingHom (X*C (liftR (shift H))⁻¹)).comp (mapRingHom liftR)

theorem straighten_C (H : ℕ) (v : R) : straighten H (C v) = C (liftR v) := by
  rw [straighten,RingHom.comp_apply,coe_mapRingHom,coe_compRingHom_apply,map_C,C_comp]

theorem straighten_linear (H : ℕ) (v : R) :
    straighten H (X*C (shift H)-C v) = X-C (liftR v) := by
  rw [map_sub,straighten_C,map_mul,straighten_C,straighten,RingHom.comp_apply,
    coe_mapRingHom,coe_compRingHom_apply,map_X,X_comp,mul_assoc,← map_mul,
    inv_mul_cancel₀ (lift_ne (Pairing.shift_ne _)),map_one,mul_one]

theorem straighten_inj (H : ℕ) : Function.Injective (straighten H) := by
  intro P Q he
  apply Polynomial.map_injective liftR lift_inj
  have hh := congrArg (fun f : FieldR[X] => f.comp (X*C (liftR (shift H)))) he
  simp only [straighten,RingHom.comp_apply,coe_mapRingHom,coe_compRingHom_apply,
    comp_assoc,mul_comp,X_comp,C_comp,mul_assoc,← map_mul,
    mul_inv_cancel₀ (lift_ne (Pairing.shift_ne _)),map_one,mul_one,comp_X] at hh
  exact hh

theorem straighten_degree (H : ℕ) (P : R[X]) : (straighten H P).natDegree ≤ P.natDegree := by
  rw [straighten,RingHom.comp_apply,coe_mapRingHom,coe_compRingHom_apply,natDegree_comp]
  have hh : (X*C (liftR (shift H))⁻¹).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  exact (Nat.mul_le_mul_left _ hh).trans (by rw [mul_one];exact natDegree_map_le)

theorem no_residue_scaled (hs : 2 ≤ S.card)
    (ha : ∀ i ∈ S, (A i).natDegree+1 < n i)
    (he : (∑ i ∈ S, A i * ∏ j ∈ S.erase i, (X*C (shift H)-C j)^(n j)) = C v) :
    v = 0 ∧ ∀ i ∈ S, A i = 0 := by
  have hh (i) (hi : i ∈ S) : (straighten H (A i)).natDegree < n i-1 :=
    (straighten_degree H _).trans_lt (by have := ha i hi;omega)
  have hw := congrArg (straighten H) he
  simp only [map_sum,map_mul,map_prod,map_pow,straighten_linear,straighten_C] at hw
  have h₀ : response liftR (fun i => n i-1+1) S (fun i => straighten H (A i)) = C (liftR v) := by
    rw [← hw,response]
    apply sum_congr rfl
    intro i hi
    congr 1
    apply prod_congr rfl
    intro j hj
    have := ha j (mem_of_mem_erase hj)
    dsimp only
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n j)]
  obtain ⟨hv,hj⟩ := no_residue lift_inj hs hh h₀
  exact ⟨lift_inj (hv.trans (map_zero _).symm),
    fun i hi => straighten_inj H ((hj i hi).trans (map_zero _).symm)⟩

end StanleyM3.Cross
