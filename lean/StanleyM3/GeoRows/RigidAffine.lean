module
public import StanleyM3.GeoRows.RigidBase

/-! If both marked columns are affine in a single rational column,
the diagonal tests kill all but the last possible charge moment.
The last one lies above the order of the new mark. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Rigidity
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L x V D : Fin m → T} {b i j : Fin m}
variable {P Q U F H : T} {γ : Fin m → ℚ}


theorem extract_factor {α : ℚ} (hl : Van u (P*C α))
    (hn : (P*C α).coeff u≠0) :
    ∃ F : T,F.coeff 0≠0 ∧ P=X^u*F := by
  rw [coeff_mul_C] at hn
  have ha := right_ne_zero_of_mul hn
  rw [mul_comm] at hl
  obtain ⟨F,hF⟩ := (hl.cancel_unit (by rw [coeff_C_zero];exact ha)).dvd
  refine ⟨F,?_,hF⟩
  have hv := left_ne_zero_of_mul hn
  rwa [hF,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at hv

theorem root_power (hD : ∀ i,Van k (D i)) (ht : Tests L D w 1 1)
    (hw : k+(m-1)*u ≤ w) (hf : F.coeff 0≠0)
    (hl : ∀ i,L i=X^u*(F*C (γ i))) (hr : r+1<m) :
    ∑ i,(D i).coeff k*γ i^r=0 := by
  have hb := Nat.mul_le_mul_right u (by omega : r≤m-1)
  have hv := (ht.low r hr).down (by omega : r*u+(k+1)≤w+1)
  rw [rescale hl] at hv
  have hh := hv.unscale.at_zero (Nat.lt_succ_self _)
  rw [moments,finsetSum_coeff] at hh
  apply mul_left_cancel₀ (pow_ne_zero r hf)
  rw [mul_zero,mul_sum,← hh]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (D i),coeff_low_mul (hD i),← constantCoeff_apply ((F*C (γ i))^r),
    map_pow,map_mul,constantCoeff_apply,constantCoeff_apply,coeff_C_zero]
  ring

theorem charge_low (hD : ∀ i,Van k (D i)) (ht : Tests L D w 1 1)
    (hw : k+(m-1)*u ≤ w) (hf : F.coeff 0≠0)
    (hl : ∀ i,L i=X^u*(F*C (γ i))) (hc : W<k+(m-1)*u) (hr : r<m) :
    Van (W+1) (moments L (fun i => X^k*C ((D i).coeff k)) r) := by
  by_cases h : r+1<m
  · have he := root_power hD ht hw hf hl h
    have hs : moments L (fun i => X^k*C ((D i).coeff k)) r =
        X^k*(X^u*F)^r*C (∑ i,(D i).coeff k*γ i^r) := by
      rw [moments,map_sum,mul_sum]
      exact sum_congr rfl fun i _ => by rw [hl,map_mul,map_pow,← mul_assoc (X^u),mul_pow];ring
    rw [hs,he,map_zero,mul_zero];exact Van.zero _
  rw [show r=m-1 by omega,rescale hl]
  apply Van.down _ hc
  rw [add_comm k]
  apply Van.scale
  exact Van.sum fun i _ => (show Van k (X^k*C ((D i).coeff k)) from dvd_mul_right _ _).right _

variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem affine_scaled (b : Fin m) (hf : F.coeff 0≠0) (hh : H.coeff 0≠0)
    (hl : ∀ i,offset E b i=X^u*(F*C (γ i)))
    (hz : ∀ i,Z i-Z b=X^u*(H*C (γ i))) : False := by
  let x := fun i => F*C (γ i)
  have hi : Function.Injective (value x) := by
    intro i j he
    by_contra hn
    have hx : γ i=γ j := by
      simp only [value,x,coeff_mul_C] at he
      exact mul_left_cancel₀ hf he
    have hp := congrArg₂ (·-·) (hl i) (hl j)
    rw [offset,offset,sub_sub_sub_cancel_right,hx,sub_self] at hp
    exact (q.e_order i j hn).2 (by rw [hp,coeff_zero])
  have ht := shifted_test q.regularD b
  have hw := size_lower (floorE q b) q.start (shifted_edge q.regularD q.headD b)
  have hc : W<k+e+(m-1)*u := by have := cost_upper q b hl hi;omega
  apply triangle (by have := q.size;omega) (shifted_test q.regularV b)
    (shifted_edge q.regularV q.headV b) hf hh (initial_sum q) (U:=F*Z b)
  intro r hr
  have he := (charge_low (D:=delta A A') q.start ht hw hf hl hc hr).left F
  convert he using 1
  simp only [moments,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [delta,q.newmark,delta,pow_succ,show E i-E b=X^u*(F*C (γ i)) from hl i,show Z i=X^u*(H*C (γ i))+Z b from
    sub_eq_iff_eq_add.mp (hz i)]
  ring

theorem affine (hl : ∀ i j,E i-E j=P*C (γ i-γ j))
    (hz : ∀ i j,Z i-Z j=Q*C (γ i-γ j)) : False := by
  obtain ⟨i,b,hn,he⟩ := q.achieved
  have he₁ := q.e_order i b hn
  have he₂ := q.z_order i b hn
  rw [he,hl] at he₁
  rw [he,hz] at he₂
  obtain ⟨F,hf,hP⟩ := extract_factor he₁.1 he₁.2
  obtain ⟨H,hh,hQ⟩ := extract_factor he₂.1 he₂.2
  exact affine_scaled q b (γ:=fun i => γ i-γ b) hf hh
    (fun i => by rw [offset,hl,hP,mul_assoc]) (fun i => by rw [hz,hQ,mul_assoc])

end StanleyM3.GeoRows.Rigidity
