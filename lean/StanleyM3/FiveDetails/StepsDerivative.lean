module
public import StanleyM3.FiveDetails.Steps

/-! A selected mixed derivative reads the unique term of highest mark degree. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}


theorem pd_past (a i t : ℕ) (ht : i<t) : pd a t (StanleyM3.p a^i)=0 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le ht
  rw [hn]
  clear hn ht
  induction n with
  | zero => exact Cross.pd_higher _ _
  | succ n ih => rw [← Nat.add_assoc,pd_succ,ih,map_zero]

theorem p_free (h : e≠a) (t : ℕ) : pderiv a (StanleyM3.p e^t)=0 := by
  rw [MvPolynomial.pderiv_pow,StanleyM3.p,pderiv_X_of_ne h,mul_zero]

theorem cell_mix (hx : pderiv a F=0) (hz : pderiv (a-k) F=0) (ha : a-k≠a) (r t n i : ℕ) :
    mix a (a-k) r t (cell a k n i F) =
      F*(-1:R)^n * pd a r (StanleyM3.p a^n) * pd (a-k) t (StanleyM3.p (a-k)^i) := by
  have hx₁ : pderiv a (F*(-1:R)^n * StanleyM3.p (a-k)^i)=0 := by
    rw [pderiv_mul,p_free ha,pderiv_mul,hx,MvPolynomial.pderiv_pow]
    simp
  have hz₁ : pderiv (a-k) (F*(-1:R)^n * pd a r (StanleyM3.p a^n))=0 := by
    rw [pderiv_mul,pd_comm,p_free ha.symm,pderiv_mul,hz,MvPolynomial.pderiv_pow]
    simp
  rw [mix,show cell a k n i F=F*(-1:R)^n * StanleyM3.p (a-k)^i*StanleyM3.p a^n by
    rw [cell,neg_pow];ring,pd_const_mul hx₁,mul_right_comm,pd_const_mul hz₁]

theorem stair_nonzero (hx : pderiv a F=0) (hz : pderiv (a-k) F=0)
    (ha : a-k≠a) (hf : F≠0) :
    mix a (a-k) (N-t) t (stair a k N t F)≠0 := by
  have he : mix a (a-k) (N-t) t (∑ i ∈ range t,cell a k (N-1-i) i F)=0 := by
    rw [Cross.mix_sum]
    exact sum_eq_zero fun i hi => by
      rw [cell_mix hx hz ha,pd_past _ _ _ (mem_range.mp hi),mul_zero]
  rw [stair,mix,pd_add,pd_add,← mix,← mix,he,add_zero,cell_mix hx hz ha,
    Cross.pd_pow,Cross.pd_pow]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hf (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

variable (p : Point g x y q w j)
include p

theorem Point.discr_pure (i : Fin m) : Pure ((m-1)*k) (Gamma.discr x k i) := by
  have he (t : Fin m) : wt (label k (x t)-label k (x i))=C (label k (x t)-label k (x i))*X^k :=
    p.node_pure t i
  rw [Pure,Gamma.discr,map_prod,map_prod]
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    ← pow_mul,Nat.mul_comm k]

theorem Point.eps_pure (μ : ℕ) (i : Fin m) :
    Pure (μ+(m-1)*k) (eps k j μ a x y i) :=
  Pairing.pure_mul (layer_pure ..) (p.discr_pure i)

end StanleyM3.FiveDetails
