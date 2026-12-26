module
public import StanleyM3.Many.Network

/-! Translation, reduction modulo the node polynomial, and rescaling
of the moment tests at an initial contact. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Rigidity
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L x V D : Fin m → T} {b i j : Fin m}
variable {P Q U F H : T} {γ : Fin m → ℚ}

open Moments (rootsPoly rootsPoly_at rootsPoly_degree)

theorem poly_low {R : T[X]} (h : ∀ r≤R.natDegree, Van n (moments x D r)) :
    Van n (∑ i,D i*R.eval (x i)) := by
  simp only [eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  apply Van.sum
  intro r hr
  have hv := (h r (Nat.le_of_lt_succ (mem_range.mp hr))).left (R.coeff r)
  rw [moments,mul_sum] at hv
  simp only [mul_left_comm (R.coeff r)] at hv
  exact hv

theorem extend_low (hm : 0<m) (h : ∀ r<m, Van n (moments x D r)) (r : ℕ) :
    Van n (moments x D r) := by
  let R := X^r %ₘ rootsPoly x
  have hd : R.natDegree<m := by
    have hm₁ : rootsPoly x≠1 := by
      intro he
      have := rootsPoly_degree x
      rw [he,natDegree_one] at this
      omega
    exact (natDegree_modByMonic_lt _ (show (rootsPoly x).Monic from Lagrange.nodal_monic ..)
      hm₁).trans_eq (rootsPoly_degree x)
  have he (i) : R.eval (x i)=(x i)^r := by
    rw [show R=X^r %ₘ rootsPoly x from rfl,modByMonic_eq_sub_mul_div,eval_sub,
      eval_mul,rootsPoly_at,zero_mul,sub_zero,eval_pow,eval_X]
  simpa only [he,moments] using poly_low (R:=R) (fun j hj => h j (hj.trans_lt hd))

theorem shifted (a : T) (h : ∀ j≤r, Van n (moments x D j)) :
    Van n (moments (fun i => x i-a) D r) := by
  have hv := poly_low (R:=(X-C a)^r) (x:=x) (D:=D) (n:=n)
    (fun j hj => h j (by rwa [natDegree_pow,natDegree_X_sub_C,mul_one] at hj))
  simpa only [moments,eval_pow,eval_sub,eval_X,eval_C] using hv

theorem shifted_test (ht : Tests E V n 1 1) (b : Fin m) :
    Tests (fun i => E i-E b) V n 1 1 :=
  ⟨fun _ => shifted _ fun j _ => ht.all j,fun _ hr => shifted _ fun j hj => ht.low j (by omega)⟩

theorem shifted_edge (ht : Tests E V n 1 1) (he : edge E V n 1≠0) (b : Fin m) :
    edge (fun i => E i-E b) V n 1≠0 := by
  rw [← ((shifted_test ht b).node (by decide) b).coeff,den]
  simp only [sub_sub_sub_cancel_right]
  exact (ht.node (by decide) b).coeff.trans_ne he

theorem rescale (h : ∀ i,L i=X^u*x i) (D : Fin m → T) (r : ℕ) :
    moments L D r=X^(r*u)*moments x D r := by
  rw [moments,moments,mul_sum]
  exact sum_congr rfl fun i _ => by rw [h,mul_pow,← pow_mul,Nat.mul_comm u];ring

theorem size_lower (h : ∀ i,Van u (L i)) (hv : ∀ i,Van s (V i))
    (he : edge L V W 1≠0) : s+(m-1)*u ≤ W := by
  have hh : Van (s+(m-1)*u) (moments L V (m-1)) := by
    apply Van.sum
    intro i _
    apply (hv i).mul
    rw [Van,Nat.mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (h i).dvd _
  exact le_of_not_gt fun h => he (hh.at_zero h)

theorem reduced_test (hm : 0<m) (hs : s+(m-1)*u=W)
    (ht : Tests L V W 1 1) (he : edge L V W 1≠0) (h : ∀ i,L i=X^u*x i) :
    Tests x V s 1 1 ∧ edge x V s 1≠0 := by
  have hv := (ht.all (m-1)).term
  have hh := hv.coeff.trans_ne he
  rw [rescale h] at hv hh
  rw [← hs,Nat.add_comm s] at hv hh
  have he' : edge x V s 1≠0 := hv.unscale.coeff.trans_ne hh
  have hl (r : ℕ) (hr : r+1<m) : Van (s+1) (moments x V r) := by
    have hb := Nat.mul_le_mul_right u (show r≤m-1 by omega)
    have h₀ := (ht.low r hr).down (by omega : r*u+(s+1) ≤ W+1)
    rw [rescale h] at h₀
    exact h₀.unscale
  refine ⟨⟨extend_low hm ?_,hl⟩,he'⟩
  intro r hr
  by_cases hr' : r+1<m
  · exact (hl _ hr').down (Nat.le_succ _)
  rw [show r=m-1 by omega]
  exact hv.unscale.low

end StanleyM3.GeoRows.Rigidity
