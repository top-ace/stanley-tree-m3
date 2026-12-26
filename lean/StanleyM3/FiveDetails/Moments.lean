module
public import StanleyM3.FiveDetails.Leading

/-! The common series of the derivative differences over the fraction field. -/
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
open Moments (alpha)
open Gamma (pts)
def liftF (F : R) : Fr[X] := (wt F).map emb

theorem coeff_liftF (F : R) (i : ℕ) : (liftF F).coeff i=emb (layer F i) :=
  coeff_map ..

theorem lift_low (hh : Agree n F 0) : X^n ∣ liftF F := by
  exact X_pow_dvd_iff.mpr fun i hi => by rw [coeff_liftF,agree_zero.mp hh _ hi,map_zero]

theorem lift_ne (hh : Starts n F) : (liftF F).coeff n≠0 := by
  rw [coeff_liftF];exact Pairing.emb_ne hh.2

def commonSeries (a k j : ℕ) (x y : Fin m → RTree) (b : Fin m) :=
  C (alpha (pts k x) b)⁻¹*liftF (jump a j x y b)

variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.moment (he : n+k*r<μ+(m-1)*k) :
    ∑ i,layer (jump a j x y i) n*nodes k x i^r = 0 := by
  obtain ⟨b,z,hbz⟩ := v₀.indices
  have hh := agree_zero.mp (v₀.dual hbz r) _ he
  rw [Pairing.layer_sum] at hh
  exact Eq.trans (sum_congr rfl fun i _ => by
    have hp : Pure (k*r) (nodes k x i^r) := Pairing.pure_pow (layer_pure ..) r
    rw [Path.layer_product_pure _ hp,ite_eq_left (by omega),Nat.add_sub_cancel]) hh

theorem Variation.proportional (hn : n<μ+k) :
    ∃ c : Fr, ∀ i, (liftF (jump a j x y i)).coeff n=alpha (pts k x) i*c := by
  have hh (r : ℕ) (hr : r+0+1<m) : ∑ i,(liftF (jump a j x y i)).coeff n*pts k x i^r=0 := by
    have h := Nat.mul_le_mul_left k (show r+1≤m-1 by omega)
    rw [Nat.mul_succ,mul_comm k (m-1)] at h
    have hv := congrArg emb (v₀.moment (n:=n) (r:=r) (by omega))
    simpa only [coeff_liftF,pts,nodes,map_sum,map_mul,map_pow,map_zero] using hv
  obtain ⟨P,hP,hv⟩ := (Moments.low_moments_iff (d:=0) v₀.distinct _).mp hh
  refine ⟨P.coeff 0,fun i => (hv i).trans ?_⟩
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP),eval_C,coeff_C_zero]

theorem Variation.common_order (i : Fin m) : X^μ ∣ commonSeries a k j x y i ∧
    (commonSeries a k j x y i).coeff μ≠0 := by
  refine ⟨dvd_mul_of_dvd_right (lift_low (v₀.least i)) _,?_⟩
  rw [commonSeries,coeff_C_mul]
  exact mul_ne_zero (inv_ne_zero (Moments.alpha_ne v₀.distinct i)) (lift_ne (v₀.all_start i))

theorem Variation.common_series (b i : Fin m) :
    X^(μ+k) ∣ liftF (jump a j x y i)-C (alpha (pts k x) i)*commonSeries a k j x y b := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  obtain ⟨c,hc⟩ := v₀.proportional hn
  rw [coeff_sub,coeff_C_mul,commonSeries,coeff_C_mul,hc,hc,
    inv_mul_cancel_left₀ (Moments.alpha_ne v₀.distinct b),sub_self]

end StanleyM3.FiveDetails
