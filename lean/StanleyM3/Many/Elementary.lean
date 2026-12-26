module
public import StanleyM3.Many.Select

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

def lifted (A Y : Fin m → T) : T[X] := ∏ i, (X*C (Y i)+C (A i))

theorem lifted_eval (A Y : Fin m → T) (p : T) :
    (lifted A Y).eval p = ∏ i, (p*Y i+A i) := by
  simp only [lifted,eval_prod,eval_add,eval_C,eval_mul,eval_X]

theorem lifted_coeff (A Y : Fin m → T) (k : ℕ) :
    (lifted A Y).coeff k =
      ∑ s ∈ univ.powersetCard k, (∏ i ∈ s,Y i) * (∏ i ∈ univ \ s,A i) := by
  rw [lifted,prod_add,finsetSum_coeff,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib,prod_const,← map_prod,← map_prod,mul_assoc,← map_mul,mul_comm,
    coeff_C_mul_X_pow]
  simp only [eq_comm (a:=k)]

theorem lifted_one (Y : Fin m → T) (k : ℕ) :
    (lifted 1 Y).coeff k = elem Y k := by
  simp only [lifted_coeff,Pi.one_apply,prod_const_one,mul_one,elem,esymm_map_val]

theorem lifted_zero (A Y : Fin m → T) : (lifted A Y).coeff 0 = ∏ i,A i := by
  rw [coeff_zero_eq_eval_zero,lifted_eval]
  simp

theorem lifted_scaled (Y A U : Fin m → T) (D : T) (h : ∀ i,A i*U i=D) (k : ℕ) :
    D^k * (lifted A Y).coeff k = (∏ i,A i) * elem (fun i => U i*Y i) k := by
  rw [lifted_coeff,elem,esymm_map_val,mul_sum,mul_sum]
  apply sum_congr rfl
  intro s hs
  have h₀ : (∏ i ∈ s,A i)*(∏ i ∈ s,U i)=D^k := by
    rw [← prod_mul_distrib]
    simp only [h,prod_const,(mem_powersetCard.mp hs).2]
  rw [← h₀,prod_mul_distrib,← prod_sdiff (mem_powersetCard.mp hs).1 (f:=A)]
  ring

theorem unit_product (h : ∀ i, (A i).coeff 0≠0) : (∏ i,A i).coeff 0≠0 := by
  rw [← constantCoeff_apply,map_prod]
  exact prod_ne_zero_iff.mpr fun i _ => h i

theorem moments_lift (h : ∀ i, A i*U i=D) (h' : ∀ i, A' i*U' i=D)
    (hu : ∀ i,(A i).coeff 0≠0)
    (hc : ∀ k<m, Van n ((lifted A Y-lifted A' Y').coeff k)) (hk : k<m) :
    Van n (power (fun i => U i*Y i) k-power (fun i => U' i*Y' i) k) := by
  have h₀ := hc 0 (by omega)
  rw [coeff_sub,lifted_zero,lifted_zero] at h₀
  apply power_low
  intro j hj
  have hh := (hc j (hj.trans_lt hk)).left (D^j)
  rw [coeff_sub,mul_sub,lifted_scaled Y A U D h,lifted_scaled Y' A' U' D h'] at hh
  apply Van.cancel_unit (p:=∏ i,A i) _ (unit_product hu)
  rw [mul_sub]
  exact hh.trans (by rw [← sub_mul];exact h₀.symm.right _)

end StanleyM3.Many
