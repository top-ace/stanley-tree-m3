module
public import StanleyM3.Track.Secant

/-! The first variation of A determines the full normalized difference
column of E. The common factor is fixed by dividing a single varying
difference by its nonzero rational constant coefficient. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Track
open Polynomial Finset StanleyM3.Many
open scoped Classical
variable {m n k a b c d e f r h u g w W : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {x y z : Fin m → T} {D L : Fin m → T}
variable {p q t : T} {α β γ : ℚ}

def jumpAt (A : Fin m → T) (k : ℕ) (i j : Fin m) := (A i).coeff k-(A j).coeff k

theorem factorize (h : ¬constantAt A k) (hn : 0<n)
    {R V : T} (hr : R.coeff 0≠0)
    (he : ∀ i j, Van n (C (jumpAt A k i j)*R - (x i-x j)*V)) :
    ∃ (α : ℚ) (F : T), α≠0 ∧ F.coeff 0=1 ∧
      (∀ i j, jumpAt A k i j=α*(x i-x j).coeff 0) ∧
      ∀ i j, Van n ((x i-x j) - C ((x i-x j).coeff 0)*F) := by
  unfold constantAt at h
  push Not at h
  obtain ⟨a,b,hb⟩ := h
  have hh (i j) : jumpAt A k i j*R.coeff 0 = (x i-x j).coeff 0*V.coeff 0 := by
    simpa only [coeff_zero_eq_eval_zero,eval_mul,eval_C] using (he i j).same hn
  have ha : jumpAt A k a b ≠ 0 := sub_ne_zero.mpr hb
  have hv := (hh a b).symm.trans_ne (mul_ne_zero ha hr)
  let α := V.coeff 0 / R.coeff 0
  have hα : α ≠ 0 := div_ne_zero (right_ne_zero_of_mul hv) hr
  have hc (i j) : jumpAt A k i j=α*(x i-x j).coeff 0 := by
    unfold α
    apply mul_right_cancel₀ hr
    rw [hh,mul_right_comm _ _ (R.coeff 0),div_mul_cancel₀ _ hr,mul_comm]
  let B := (x a-x b).coeff 0
  have hB : B ≠ 0 := left_ne_zero_of_mul hv
  refine ⟨α,C B⁻¹ * (x a-x b),hα,?_,hc,fun i j => ?_⟩
  · rw [coeff_C_mul,show (x a-x b).coeff 0=B from rfl,inv_mul_cancel₀ hB]
  have ht := (he i j).sub ((he a b).left (C ((x i-x j).coeff 0)*C B⁻¹))
  rw [hc,hc a b,map_mul,map_mul,show (x a-x b).coeff 0=B from rfl] at ht
  apply Van.cancel_unit (p:=V) _ (right_ne_zero_of_mul hv)
  have hu : C B⁻¹ * (C B:T)=1 := by rw [← map_mul,inv_mul_cancel₀ hB,map_one]
  convert ht.opp using 1
  linear_combination -(C α * C ((x i-x j).coeff 0) * R) * hu

theorem mid_scaled (hs : ∀ i, Van e (y i-z i))
    (hy : ∀ i j, Van e ((y i-y j)-C (jumpAt A k i j)*p)) (i j : Fin m) :
    Van e (mid y z i-mid y z j-2*(C (jumpAt A k i j)*p)) := by
  convert ((hy i j).left 2).sub ((hs i).sub (hs j)) using 1
  rw [mid,mid]; ring


variable (H : Network k d e u w W A A' E B B' Z J ρ)
include H

theorem initial_coeff (h : ¬ constantAt A k)
    (hp : ∀ i j, Van (k+e)
      ((A i-A j)-X^k*C (jumpAt A k i j)*p)) : p.coeff 0=1 := by
  unfold constantAt at h
  push Not at h
  obtain ⟨i,j,hi⟩ := h
  have hh := (hp i j).same (show k < k+e by have := H.pos;omega)
  rw [mul_assoc,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_C_mul,coeff_sub] at hh
  apply mul_left_cancel₀ (sub_ne_zero.mpr hi)
  rw [mul_one];exact hh.symm

theorem first_coordinates (h : ¬constantAt A k) :
    ∃ (x : Fin m → T) (R V : T), R.coeff 0 ≠ 0 ∧
      (∀ i j, E i-E j=X^u*(x i-x j)) ∧
      ∀ i j, Van e (C (jumpAt A k i j)*R - (x i-x j)*V) := by
  have hl := H.low
  have hw := H.wide
  have hd := H.base
  have hk : e≤k := by omega
  have ht := open_at H (n:=k) (by omega) (by omega) H.uniform
  obtain ⟨a,b,x,y,z,hx,hy,hz⟩ := ht.coordinates
  obtain ⟨f,hg⟩ := ht.grid hx hy hz
  obtain ⟨U,V,hU,hs⟩ := means hg
  obtain ⟨P,hP⟩ := H.vary h
  have h₀ := initial_coeff H h hP
  have he (i j) : E i-E j=X^u*(x i-x j) := by
    have hh := rescale_diff hx hx i j
    rw [times_sub,show k = k-u+u from (Nat.sub_add_cancel (by omega : u≤k)).symm] at hh
    rw [Nat.add_sub_cancel,pow_add, mul_assoc] at hh
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hh
  have hyz (i) : Van e (y i-z i) := by
    have hh := H.start i
    rw [rescale_diff hy hz] at hh
    exact hh.unscale
  have hyy (i j) : Van e ((y i-y j)-C (jumpAt A k i j)*P) := by
    have hh := hP i j
    rw [rescale_diff hy hy,mul_assoc,← mul_sub] at hh
    exact hh.unscale
  refine ⟨x,2*P*U,V,?_,he,fun i j => ?_⟩
  · rw [← constantCoeff_apply,map_mul,map_mul,map_ofNat,constantCoeff_apply,
      constantCoeff_apply,h₀,mul_one]
    exact mul_ne_zero (by norm_num) hU
  convert ((hs i j).down hk).sub ((mid_scaled hyz hyy i j).right U) using 1
  ring

end StanleyM3.Track
