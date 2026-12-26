module
public import StanleyM3.Cross.Vandermonde

/-! Divided powers and their precision close to the diagonal. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Pairing (WeightAt)
variable {n d i j k r e : ℕ} {A B F G U V : R}

def between (A B : R) : ℕ → R
  | 0 => 1
  | j+1 => A * between A B j + B^(j+1)

theorem between_eq (A B : R) (j : ℕ) :
    (A-B)*between A B j = A^(j+1) - B^(j+1) := by
  induction j with
  | zero => simp [between]
  | succ j ih =>
    rw [between,pow_succ A (j+1),pow_succ B (j+1)]
    linear_combination A * ih

theorem between_at (ha : WeightAt F n A) (hb : WeightAt G n A) (j : ℕ) :
    WeightAt (between F G j) (j*n) (((j+1:ℕ):R)*A^j) := by
  induction j with
  | zero => simp [between];exact ⟨fun _ h => by omega,by simp [layer]⟩
  | succ j ih =>
    have hv := ha.mul ih
    rw [add_comm,← Nat.succ_mul] at hv
    rw [between]
    convert hv.add (weight_pow hb (j+1)) using 1
    push_cast
    ring

theorem precise_mul (hF : Agree (d+e) F G) (hF' : Agree d F 0)
    (hU : Agree (r+e) U V) (hV : Agree r V 0) :
    Agree (d+r+e) (F*U) (G*V) := by
  rw [← agree_sub,show F*U-G*V=F*(U-V)+(F-G)*V by ring]
  have h₁ := hF'.vanish_mul (agree_sub.mpr hU)
  have h₂ := (agree_sub.mpr hF).vanish_mul hV
  rw [← add_assoc] at h₁
  rw [add_right_comm] at h₂
  exact h₁.vanish_add h₂

theorem precise_pow (hF : Agree (d+e) F G) (hF' : Agree d F 0) (hG : Agree d G 0)
    (j : ℕ) : Agree (j*d+e) (F^j) (G^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero];exact Agree.refl _ _
  | succ j ih =>
    rw [pow_succ',pow_succ',Nat.succ_mul,Nat.add_comm (j*d)]
    exact precise_mul hF hF' ih (hG.pow_zero j)

theorem between_merge (hF : Agree (d+e) F G) (hF' : Agree d F 0)
    (j : ℕ) : Agree (j*d+e) (between F G j) ((j+1:ℕ) • F^j) := by
  have hG := (hF.symm.mono (Nat.le_add_right _ _)).trans hF'
  induction j with
  | zero => simp [between];exact Agree.refl _ _
  | succ j ih =>
    have hh := hF'.vanish_mul (agree_sub.mpr ih)
    rw [mul_sub,agree_sub,mul_smul_comm,← add_assoc,add_comm d,← Nat.succ_mul,← pow_succ'] at hh
    rw [between,add_smul,one_smul]
    exact hh.add (precise_pow hF.symm hG hF' _)

theorem pair_power (hF : Agree (d+e) F G) (hF' : Agree d F 0)
    (j : ℕ) : Agree (d+e+(j*d+e)) (F^(j+1)-G^(j+1)) ((j+1:ℕ) • ((F-G)*F^j)) := by
  have hh := (agree_sub.mpr hF).vanish_mul (agree_sub.mpr (between_merge hF hF' j))
  rw [mul_sub,between_eq,mul_smul_comm,agree_sub] at hh
  exact hh

end StanleyM3.Cross
