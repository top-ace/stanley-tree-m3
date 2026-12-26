module
public import StanleyM3.FiveDetails.GammaDerivative

/-! Weighted derivative comparison at a junction, with no restriction on repeated occurrences of the new mark. -/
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
open Gamma (contraction weights)
open StanleyM3.Path (plug span)
variable {W : Fin m → R}

def dP (r : ℕ) (t : RTree) := pderiv r t.P

theorem derivative_omits {z : RTree} (ho : z.order=d) (hr : 0<r) (hd : r≤d) :
    Agree (d-r) (slope r z) (dP r z) := by
  intro i hi
  have hh := Connected.pderiv_Q_below z hi (by omega)
  rw [ho,Nat.sub_sub_self hd] at hh
  exact hh

theorem weighted_omits (hp : ∀ i,Pure e (W i)) (hx : ∀ i,(x i).order=d)
    (hy : ∀ i,(y i).order=d) (hr : 0<r) (hd : r≤d) :
    Agree (d-r+e) (contraction x y W (slope r)) (contraction x y W (dP r)) := by
  apply agree_sum
  intro i _
  rw [← agree_sub,← sub_mul]
  exact (agree_sub.mpr ((derivative_omits (hy i) hr hd).sub
    (derivative_omits (hx i) hr hd))).vanish_mul (Pairing.weight_pure (hp i)).low

theorem weighted_rejoin (hp : ∀ i,Pure e (W i)) (hx : ∀ i,(x i).order=d)
    (hy : ∀ i,(y i).order=d) (hr : 0<r) (hd : r≤d) :
    contraction x y W (slope r) = contraction x y W (label (d-r)) +
      contraction x y W (dP r) + complete (d-r+e) (contraction x y W (dP r)) := by
  have he (z : RTree) (hz : z.order=d) :
      slope r z=label (d-r) z+dP r z+complete (d-r) (dP r z) := by
    have hh := Connected.pderiv_Q z (j:=d-r) (by omega)
    rw [hz,Nat.sub_sub_self hd] at hh
    exact hh
  have hsub (F G : R) : complete (d-r) (F-G) = complete (d-r) F-complete (d-r) G := by
    simp only [complete,Path.layer_sub,mul_sub,sum_sub_distrib]
  rw [contraction,contraction,contraction,Path.complete_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [he _ (hy i),he _ (hx i),Path.complete_product _ (hp i) (by omega),Nat.add_sub_cancel,hsub]
  ring

theorem weighted_exact (hp : ∀ i,Pure e (W i)) (hx : ∀ i,(x i).order=d)
    (hy : ∀ i,(y i).order=d) (hd : r<d)
    (hh : Agree (d-r+e) (contraction x y W (dP r)) 0) :
    contraction x y W (dP r)=0 := by
  apply hh.eq_of_bound _ (by simp;omega)
  rw [contraction,map_sum]
  refine lt_of_le_of_lt (b:=d-1-r+e) (natDegree_sum_le_of_forall_le _ _ ?_) (by omega)
  intro i _
  rw [map_mul,map_sub,hp]
  refine natDegree_mul_le.trans (Nat.add_le_add ((natDegree_sub_le ..).trans (max_le ?_ ?_))
    (natDegree_C_mul_X_pow_le ..))
  · exact pd_bound (Nat.le_sub_one_of_lt ((y i).P_degree.trans_eq (hy i))) r
  exact pd_bound (Nat.le_sub_one_of_lt ((x i).P_degree.trans_eq (hx i))) r

theorem link_dP (t : RTree) (P : List RTree) (ht : t.order≤r) :
    contraction (plug (t::P) ∘ x) (plug (t::P) ∘ y) W (dP r)=
      contraction (plug P ∘ x) (plug P ∘ y) W (slope r) * t.P := by
  rw [contraction,contraction,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_def,plug,dP,Path.P_link,pderiv_mul,
    Connected.pderiv_of_degree (t.P_degree.trans_le ht),slope]
  ring

end StanleyM3.FiveDetails
