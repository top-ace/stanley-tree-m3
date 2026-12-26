module
public import StanleyM3.FiveDetails.Projection

/-! An explicit lift of the value at the formal root within one weight interval. -/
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
open Cross (Band)

def cell (a k r t : ℕ) (F : R) := F*(-StanleyM3.p a)^r*StanleyM3.p (a-k)^t
def stair (a k N t : ℕ) (F : R) :=
  cell a k (N-t) t F + ∑ i ∈ range t,cell a k (N-1-i) i F

theorem cell_pure (hF : Pure n F) (a k r t : ℕ) :
    Pure (n+r*a+t*(a-k)) (cell a k r t F) := by
  have hn : Pure a (-StanleyM3.p a) := by rw [Pure,map_neg,wt_p,map_neg];ring
  rw [cell,Nat.mul_comm r,Nat.mul_comm t]
  exact Pairing.pure_mul (Pairing.pure_mul hF (Pairing.pure_pow hn _))
    (Pairing.pure_pow (wt_p _) _)

theorem cell_weight (hF : Pure n F) (hk : k≤a) (hr : r+t=N) :
    Pure (n+N*a-t*k) (cell a k r t F) := by
  have hh : t*(a-k)+t*k=t*a := by rw [← Nat.mul_add,Nat.sub_add_cancel hk]
  have hv : r*a+t*a=N*a := by rw [← Nat.add_mul,hr]
  rw [show n+N*a-t*k=n+r*a+t*(a-k) by omega]
  exact cell_pure hF ..

theorem stair_step (a k N t : ℕ) (F : R) (ht : t<N) :
    stair a k N (t+1) F=cell a k (N-t-1) (t+1) F+cell a k (N-t-1) t F+
      ∑ i ∈ range t,cell a k (N-1-i) i F := by
  rw [stair,sum_range_succ,show N-(t+1)=N-t-1 by omega,show N-1-t=N-t-1 by omega]
  ring

theorem stair_eval (hf : pderiv a F=0) (ha : a-k≠a) (ht : t≤N) :
    subst a (-(1+StanleyM3.p (a-k))) (stair a k N t F)=(1+StanleyM3.p (a-k))^N*F := by
  induction t with
  | zero => simp [stair,cell,HighCol.fixed hf,mul_comm]
  | succ t ih =>
    rw [stair_step _ _ _ _ _ ht,← ih (by omega),stair,map_add,map_add,map_add (subst ..)]
    apply congrArg (· + _)
    simp only [cell,map_mul,map_pow,map_neg,HighCol.fixed hf,subst_at,subst_ne _ ha,neg_neg]
    conv_rhs => rw [show N-t=N-t-1+1 by omega,pow_succ]
    rw [pow_succ]
    ring

theorem stair_band (hF : Pure (μ+N*k) F) (hk : k≤a) (hN : 0<N)
    (hu : μ+N*k<a) (hj : j<a) (ht : t≤N) (hl : μ+(N-t)*k≤j)
    (hh : ∀ i,i<t → j<μ+(N-i)*k) :
    Band ((N-1)*a+j) a (stair a k N t F) := by
  have he : (N-1)*a+a=N*a := by rw [← Nat.succ_mul,show (N-1).succ=N by omega]
  have hv (i) (hi : i≤N) : (N-i)*k+i*k=N*k := by rw [← Nat.add_mul,Nat.sub_add_cancel hi]
  have h₁ := hv t ht
  refine Band.add (Band.of_pure (cell_weight hF hk (show N-t+t=N by omega))
    (by omega) (by omega)) ?_
  have hcell (i : ℕ) (hi : i∈range t) :
      Band ((N-1)*a+j) a (cell a k (N-1-i) i F) := by
    have hi₀ := mem_range.mp hi
    have := hh i hi₀
    have := hv i (by omega)
    exact Band.of_pure (cell_weight hF hk (show N-1-i+i=N-1 by omega)) (by omega) (by omega)
  exact ⟨agree_sum_zero (fun i hi => (hcell i hi).1),by
    rw [map_sum];exact natDegree_sum_le_of_forall_le _ _ fun i hi => (hcell i hi).2⟩

end StanleyM3.FiveDetails
