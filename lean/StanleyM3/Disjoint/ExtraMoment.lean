module
public import StanleyM3.Disjoint.Quiet

/-! The extra moment when no new segment varies through u.
The common and the varying first-order contributions are separated
before any division by the formal parameter. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial RTree M3
open Obstruction (skipCost skipCost_coeff)
open Pairing (bracket)
variable {a m s c k n i j t e d : ℕ} {l h u v : Multiset RTree} {x y z : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}
variable {V : RTree → Series}

theorem Close.cancel_power {F G : Series}
    (h : Close (d+e) (X^e*F) (X^e*G)) : Close d F G := by
  apply Close.of_coeff
  intro i hi
  have he := h.coeff (show i+e < d+e by omega)
  rwa [coeff_X_pow_mul,coeff_X_pow_mul] at he

namespace Record
variable (r : Record q)

def deltaB (G : Series) (x : RTree) := G * r.E₀ x - r.B₀ x
def leadingB (V : RTree → Series) (G : Series) (x : RTree) := r.L x * r.Γ x + G * V x

theorem B_quiet (tr : Trail q strong r) (hs : r.Quiet r.geo) (hb : LocalBudget a r.b r.geo)
    (hx : x ∈ l+h) (hz : z ∈ l+h) :
    Close (r.d+r.geo) (r.B r.geo x)
      (r.L x * (r.corrected r.geo z - X^r.geo*r.Γ x)) := by
  have he := r.corrected_transfer hx hb.outer
  rw [r.corrected_common tr hs le_rfl hb.inner _ hx _ hz,defect,ite_eq_left rfl,mul_comm (C _)] at he
  exact he

theorem deltaB_eq (tr : Trail q strong r) (hs : r.Quiet r.geo)
    (hb : LocalBudget a r.b r.geo) (hx : x ∈ l+h) (hy : y ∈ l+h) (G : Series) :
    X^r.geo * (r.deltaB G x-r.deltaB G y) =
      G*(r.slope x-r.slope y) - (r.B r.geo x-r.B r.geo y) := by
  rw [deltaB,deltaB,E₀,E₀,B₀,B₀,
    skip_sub (r.slope_agree tr hx hy),skip_sub (r.quiet_agree tr hs hb hy hx)]
  ring

theorem leadingB_eq (tr : Trail q strong r) (hs : r.Quiet r.geo)
    (hb : LocalBudget a r.b r.geo) (p₀ : EarlierPlan r j t V)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hz : z ∈ l+h) :
    Close r.d (r.deltaB (r.corrected r.geo z) x-r.deltaB (r.corrected r.geo z) y)
      (r.leadingB V (r.corrected r.geo z) x-r.leadingB V (r.corrected r.geo z) y) := by
  apply Close.cancel_power (e := r.geo)
  rw [r.deltaB_eq tr hs hb hx hy]
  have he := ((p₀.formula x hx y hy).mul_left (r.corrected r.geo z)).sub
    ((r.B_quiet tr hs hb hx hz).sub (r.B_quiet tr hs hb hy hz))
  convert he using 1
  rw [leadingB,leadingB]
  ring

theorem shifted (tr : Trail q strong r) (hs : r.Quiet r.geo) (hb : LocalBudget a r.b r.geo)
    (p₀ : EarlierPlan r j t V) (hz : z ∈ l+h) :
    ∃ U, Gen l h k (r.select j) (r.rate j t) U ∧ ∀ x ∈ l+h, Close r.d (U x)
      (pathProd z (r.b-r.d) * (r.Rseg x * r.Γ x) + r.corrected r.geo z * V x) := by
  let G := r.corrected r.geo z
  let b := r.leadingB V G z - r.deltaB G z
  refine ⟨fun x => r.deltaB G x + b,?_,?_⟩
  · exact ((Generated.scale G p₀.slope_mark).sub p₀.new_mark).add (Generated.const b)
  intro x hx
  have he := r.leadingB_eq tr hs hb p₀ hx hz hz
  have ht : Close r.d (r.deltaB G x + b) (r.leadingB V G x) := by
    rw [Close,show r.deltaB G x + b - r.leadingB V G x =
      (r.deltaB G x-r.deltaB G z)-(r.leadingB V G x-r.leadingB V G z) by unfold b; ring]
    exact he
  apply ht.trans
  rw [leadingB,L,r.current_path hx,mul_assoc]
  have hp : Close r.d (pathProd x (r.b-r.d)) (pathProd z (r.b-r.d)) :=
    (tr.prior x hx z hz _ (r.cut _ hx).2.2.1).product
  exact (hp.mul_right _).add (Close.refl ..)

end Record

theorem extramoment (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (hn : n < m) : X^r.d ∣ bracket l h (fun x => (r.Rseg x * r.Γ x)^n) := by
  obtain ⟨z,hz⟩ := q.exists_left
  have hz' : z ∈ l+h := by simp [hz]
  obtain ⟨j,t,V,p₀⟩ := plan tr
  have hb := local_budget tr hd r.positive le_rfl
  obtain ⟨U,hu,he⟩ := r.shifted tr hs hb p₀ hz'
  refine correction_moments (p₀.moments tr hd hs) q.positive tr.small r.geo_lt.le
    (path_zero z (r.b-r.d)) (P := r.Rseg z) ?_ hu (p₀.gamma tr)
    (Generated.scale (r.corrected r.geo z) p₀.coefficient) ?_ he hn
  · intro x hx
    have hh := r.geo_agree hx hz'
    rw [map_sub] at hh; exact hh
  exact fun x hx => dvd_mul_of_dvd_right (p₀.paid _ hx) _

theorem gamma_moment (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (hn : n < m) : bracket l h (fun x => r.γ x ^ n) = 0 := by
  obtain ⟨_,_,_,p₀⟩ := plan tr
  have he := (p₀.moments tr hd hs).head_power q.positive (p₀.gamma tr) hn
  apply C_injective
  rw [bracket_map,map_zero]
  simp only [map_pow]
  exact he

end StanleyM3.Disjoint
