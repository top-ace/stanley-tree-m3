module
public import StanleyM3.GeoRows.RigidWeights

/-! Close the recurrence after recovering the mixed moments. The
highest power already carries enough order without interpolation. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Rigidity
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L x V D : Fin m → T} {b i j : Fin m}
variable {P Q U F H : T} {γ : Fin m → ℚ}


theorem mixed_moments (hm : 4≤m) (hu : 0<u)
    (hγ : Function.Injective γ) (hQ : Q.coeff 0=0)
    (hL : ∀ i, Van u (L i) ∧ (L i).coeff u=γ i)
    (hZ : ∀ i, Z i=U+L i-Q*(X^u*C (γ i))) (hJ : ∀ i, Van s (J i))
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0)
    (hM : ∀ r, r+1<m → Van (s+(m-1)*u+1) (∑ i,Z i*J i*L i^r))
    (hU : U.coeff 0≠0) (hj : ∃ i,(J i).coeff s≠0)
    (r : ℕ) (hr : r<m) :
    Van (s+(m-1)*u) (∑ i,J i*(X^u*C (γ i))*L i^r) := by
  by_cases hh : r+1<m
  · exact restore hm hu hγ hQ hL hZ hJ hα hM hU hj r hh
  rw [show r=m-1 by omega]
  apply Van.sum
  intro i _
  exact ((hJ i).right _).mul (Restore.power_term (hL i).1.term (m-1)).low

theorem mixed_contradiction (hm : 4≤m) (hu : 0<u) (hQ : Q.coeff 0=0)
    (hW : (m-1)*u ≤ W) (hL : ∀ i,L i=X^u*x i)
    (hz : ∀ i,Z i=U+L i-Q*(X^u*C (value x i))) (hU : U.coeff 0≠0)
    (hz₀ : ∀ i,(Z i).coeff 0≠0)
    (hvar : ∃ i j,value x i≠value x j)
    (hJ : ∀ r,r+1<m → (∑ i,J i*C (value x i)^r)=0)
    (ht : Tests L (fun i => Z i*J i) W 1 1)
    (he : edge L (fun i => Z i*J i) W 1≠0) : False := by
  let s := W-(m-1)*u
  have hs : s+(m-1)*u=W := Nat.sub_add_cancel hW
  have hi := distinct hm hu hs hL hz hz₀ hvar hJ ht he
  obtain ⟨hJ₀,hj⟩ := exact_order hs hL hi hz₀ ht he
  have hl (i) : Van u (L i) ∧ (L i).coeff u=value x i := by
    rw [hL]
    exact ⟨dvd_mul_right _ _,by rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self];rfl⟩
  have hv (r) (hr : r+1<m) : Van (s+(m-1)*u+1) (∑ i,Z i*J i*L i^r) := by
    rw [hs];exact ht.low _ hr
  have hsum : ∑ i,J i=0 := by simpa using hJ 0 (by omega)
  apply triangle (by omega) ht he (F:=1) (H:=1) (U:=U) (by simp) (by simp) hsum
  intro r hr
  have hh := mixed_moments hm hu hi hQ hl hz hJ₀ hJ hv hU hj r hr
  rw [hs] at hh
  have hq : Van 1 (-Q) := (show Van 1 Q from (Van.bottom Q).step hQ).opp
  have hw := hq.mul hh
  rw [add_comm 1] at hw
  convert hw using 1
  simp only [one_mul,moments,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hz,pow_succ];ring

variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem track_contradiction (h : Tracks A E k e u) : False := by
  obtain ⟨i,b,hn,hρ⟩ := q.achieved
  obtain ⟨α,F,_,hf,hc,hv⟩ := h b
  have hk := q.wide.trans_le q.base
  have hu := q.pos.trans_le q.low
  have h₀ : (E i-E b).coeff u≠0 := by rw [← hρ];exact (q.e_order i b hn).2
  have h0 := track_no_charge q b (γ:=fun i => (E i-E b).coeff u) ⟨i,h₀⟩ hc hv
  have ht : Tests (offset E b) (fun i => Z i*J i) W 1 1 := by
    rw [← only_product q h0];exact shifted_test q.regularV b
  have he : edge (offset E b) (fun i => Z i*J i) W 1≠0 := by
    rw [← only_product q h0];exact shifted_edge q.regularV q.headV b
  choose x hx using fun j => (floorE q b j).dvd
  have hval (j) : (E j-E b).coeff u=value x j := by
    change (offset E b j).coeff u=_
    rw [hx,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self];rfl
  have hvar : value x i≠value x b := by
    rw [← hval,← hval,sub_self,coeff_zero];exact h₀
  have hclose (j) : Van e (x j-C (value x j)*F) := by
    have hy := hv j
    rw [hval,show E j-E b=X^u*x j from hx j,mul_assoc,← mul_sub] at hy
    exact hy.unscale
  have hm := q.size
  have hw := total_bound q
  have hJ := label_moments (by omega) q.pos q.low hw hx (floorZ q b) (q.z_unit b) hf hclose
    q.proper ht
  let Q : T := X^(k-u)*C α
  have hq : Q.coeff 0=0 :=
    (show Van (k-u) Q from dvd_mul_right _ _).at_zero (by omega)
  apply mixed_contradiction hm hu hq hw hx _ (q.z_unit b) q.z_unit ⟨i,b,hvar⟩ hJ ht he
  intro j
  rw [offset,q.marked,hc,hval,map_mul]
  unfold Q
  rw [show X^(k-u)*C α*(X^u*C (value x j))=X^k*(C α*C (value x j)) by
    rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel hk.le]]
  ring

end StanleyM3.GeoRows.Rigidity
