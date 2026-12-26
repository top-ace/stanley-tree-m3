module
public import StanleyM3.Disjoint.QuietFaces
public import StanleyM3.Disjoint.Index

/-! The extra moments and the common contact give the full Vandermonde
system for the pairwise first differences. Its constant row comes
from the old normalized slope. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open Obstruction (skipCost_coeff)
open Pairing (bracket)
variable {a m s c k i w : ℕ} {l h u v : Multiset RTree} {x y : Fin m → RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

theorem sum_slope (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (ix : Index r.γ l h x y) (ht : ∀ j, Touch r (x j) (y j) i) :
    ∑ j, ((r.slope (y j)-r.slope (x j)).coeff i) = 0 := by
  obtain ⟨_,_,_,p₀⟩ := plan tr
  have hv := (p₀.moments tr hd hs).power p₀.slope_mark (by have := q.three;omega : 1 < m)
  let z : Fin m := ⟨0,by have := q.three; omega⟩
  have hi := (ht z).bound tr
  have hh := X_pow_dvd_iff.mp hv (i-r.geo) (by omega)
  rw [bracket_coeff,ix.sum] at hh
  simp only [pow_one,Record.E₀,skipCost_coeff,Nat.add_sub_of_le (ht z).low] at hh
  rw [← neg_eq_zero,← sum_neg_distrib]
  simpa only [coeff_sub,neg_sub] using hh

theorem slope_power (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (ix : Index r.γ l h x y) (ht : ∀ j, Touch r (x j) (y j) i) (n : Fin m) :
    ∑ j, (r.slope (y j)-r.slope (x j)).coeff i * r.γ (x j)^n.val = 0 := by
  rcases n.val.eq_zero_or_pos with hn|hn
  · simp only [hn,pow_zero,mul_one]
    exact sum_slope tr hd hs ix ht
  have hh := coeff_extra tr hd hs n.isLt (show i < r.d by have := (ht n).high; omega)
  rw [ix.sum,← neg_eq_zero,← sum_neg_distrib] at hh
  simp only [neg_sub] at hh
  have he (j : Fin m) :
      (r.Rseg (y j)^n.val).coeff i*r.γ (y j)^n.val -
      (r.Rseg (x j)^n.val).coeff i*r.γ (x j)^n.val =
        n.val*((r.slope (y j) - r.slope (x j)).coeff i*r.γ (x j)^n.val) := by
    rw [ix.paired,← sub_mul,pow_edge ((ht j).R_close tr) (geom_zero (P_zero _))
      (geom_zero (P_zero _)),← coeff_sub,(ht j).R_head tr,mul_assoc]
  simp_rw [he,← mul_sum] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

theorem no_quiet (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo) : False := by
  obtain ⟨x,y,ix⟩ := indexing q.lenL (gamma_list tr hd hs) (gamma_distinct tr hd hs)
  obtain ⟨w,hr,_⟩ := quiet_rows tr hd hs
  let i := w-(m-1)*r.geo
  have ht (j) : Touch r (x j) (y j) i :=
    quiet_order tr hd hs hr (ix.mem_left j) (ix.mem_right j) (ix.paired j)
  let D (j) := (r.slope (y j)-r.slope (x j)).coeff i
  have hz : D = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ix.unique (slope_power tr hd hs ix ht)
  let z : Fin m := ⟨0,by have := q.three;omega⟩
  exact (ht z).hit (congrFun hz z)

/-- Lemma geomnext. No global half-order assumption is made for the
new position. -/
theorem geomnext (tr : Trail q strong r) (hd : r.disjoint) : ∃ e, r.Next e :=
  (r.next_or_quiet (local_budget tr hd r.positive le_rfl).inner).resolve_right
    (no_quiet tr hd)

end StanleyM3.Disjoint
