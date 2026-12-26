module
public import StanleyM3.HighCol.Shape
public import StanleyM3.Path.Frames

/-! Simultaneous descent along large children. In the interval [r,a) with
2r > a, a child of order at least r excludes any other such child. The
ordinary linear terms therefore recover its order in both trees. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open Connected (pderiv_P pderiv_of_degree)
variable {d i j r n a h : ℕ} {F G H J L : R} {x y z u v w : RTree}

theorem derive_link (hu : u.order ≤ i) (z : RTree) :
    pderiv i (link u z).P = u.P * pderiv i z.Q := by
  rw [P_link, pderiv_mul, pderiv_of_degree (u.P_degree.trans_le hu), zero_mul, zero_add]

theorem derive_tip (hu : u.order ≤ z.order) :
    pderiv z.order (link u z).P = u.P := by
  rw [derive_link hu, top_deriv rfl, mul_one]

theorem derive_beyond (hu : u.order ≤ i) (hz : z.order < i) :
    pderiv i (link u z).P = 0 := by
  rw [derive_link hu, pderiv_of_degree ((bounds z).1.trans_lt hz), mul_zero]

theorem has_tip (h : pderiv i x.P ≠ 0) : ∃ u z, x = link u z ∧ i ≤ z.order := by
  have hc : ¬∀ y ∈ x.children, y.order < i := fun hh => h (pderiv_P hh)
  push Not at hc
  obtain ⟨z, hz, hi⟩ := hc
  obtain ⟨u, he⟩ := link_of_child hz
  exact ⟨u, z, he, hi⟩

theorem pair_tip (hd : 0 < d) (hz : d < z.order) (hu : u.order ≤ d)
    (ho : (link u z).order = y.order) (hp : Near d 2 (link u z).P y.P) :
    ∃ v w, y = link v w ∧ w.order = z.order ∧ u.order = v.order := by
  have hzero : part d 0 (pderiv z.order y.P) = 1 := by
    rw [← hp.deriv hd hz.le 0 (by decide), derive_tip (hu.trans hz.le), part_P_zero]
  have hn : pderiv z.order y.P ≠ 0 := fun h => by simp [h, part] at hzero
  obtain ⟨v, w, rfl, hw⟩ := has_tip hn
  rw [order_link, order_link] at ho
  have he : w.order = z.order := by
    by_contra hh
    have hk := hp.deriv hd (hz.le.trans hw) 0 (by decide)
    rw [derive_beyond (by omega) (by omega), derive_tip (by omega), part_P_zero] at hk
    simp [part] at hk
  exact ⟨v, w, rfl, he, by omega⟩

/-- Data unchanged when an earlier segment agrees to the required
ordinary degree. The high partial derivatives refer to the first difference. -/
structure Trace (d h : ℕ) (L J : R) (x y : RTree) : Prop where
  order : x.order = y.order
  near : Near d (h+1) x.P y.P
  high : ∀ i, d ≤ i → pderiv i (part d (h+1) (x.P-y.P)) = pderiv i L * J

theorem Trace.pair (ht : Trace d h L J x y) (hd : 0 < d) (hdr : d < r)
    (hh : 0 < h) (hL : Shape d r L) (hJ : J ≠ 0) (hs : x.order ≤ r+d) :
    ∃ u v z w, x = link u z ∧ y = link v w ∧ z.order = w.order ∧ r ≤ z.order ∧
      u.order = v.order ∧ u.order ≤ d := by
  have hm := ht.high r hdr.le
  rw [hL.monic, one_mul, deriv_part hd hdr.le, map_sub] at hm
  have ho := ht.order
  have hp := ht.near.mono (show 2 ≤ h+1 by omega)
  by_cases hx : pderiv r x.P ≠ 0
  · obtain ⟨u, z, rfl, hz⟩ := has_tip hx
    rw [order_link] at hs
    obtain ⟨v, w, he, hw, hu⟩ := pair_tip hd (hdr.trans_le hz) (by omega) ho hp
    exact ⟨u, v, z, w, rfl, he, hw.symm, hz, hu, by omega⟩
  have hy : pderiv r y.P ≠ 0 := by
    intro hy
    apply hJ
    simp [← hm, hy, not_ne_iff.mp hx, part]
  obtain ⟨v, w, rfl, hw⟩ := has_tip hy
  rw [order_link] at ho
  have ho' : (link v w).order = x.order := ht.order.symm
  obtain ⟨u, z, he, hz, hv⟩ := pair_tip hd (hdr.trans_le hw) (by omega) ho'
    (fun i hi => (hp i hi).symm)
  exact ⟨u, v, z, w, he, rfl, hz, hw.trans_eq hz.symm, hv.symm, by omega⟩

theorem Trace.frame (ht : Trace d h L J (link u z) (link v w))
    (hd : 0 < d) (hz : d ≤ z.order) (hu : u.order ≤ d) (hv : v.order ≤ d)
    (ho : z.order = w.order) :
    Near d h u.P v.P ∧ part d h (u.P-v.P) = pderiv z.order L * J := by
  have hf := ht.near.deriv hd hz
  have he := ht.high z.order hz
  rw [deriv_part hd hz, map_sub] at he
  have hx := derive_tip (hu.trans hz)
  have hy : pderiv z.order (link v w).P = v.P := by
    rw [ho]
    exact derive_tip (hv.trans (hz.trans_eq ho))
  rw [hx, hy] at hf he
  exact ⟨hf, he⟩

theorem near_tail (hu : Near d n u.P v.P) (ho : z.order = w.order)
    (hp : Near d n (link u z).P (link v w).P) : Near d n z.P w.P := by
  rw [P_link, P_link] at hp
  exact (hu.cancel hp (part_P_zero ..)).toP ho

theorem link_first (hu : Near d n u.P v.P) (ho : z.order = w.order)
    (hz : Near d n z.P w.P) :
    part d n ((link u z).P-(link v w).P) = part d n (u.P-v.P) + part d n (z.P-w.P) := by
  rw [P_link, P_link, hu.product_first (hz.toQ ho), part_P_zero, part_Q_zero,
    mul_one, one_mul, hz.leading_Q ho]

theorem deriv_part_small (hi : d ≤ i) (hu : u.order ≤ d) (hv : v.order ≤ d) (n : ℕ) :
    pderiv i (part d n (u.P-v.P)) = 0 := by
  apply pderiv_of_degree
  refine (part_degree ..).trans_lt ?_
  rw [map_sub]
  exact (natDegree_sub_le ..).trans_lt
    (max_lt_iff.mpr ⟨u.P_degree.trans_le (hu.trans hi), v.P_degree.trans_le (hv.trans hi)⟩)

theorem Trace.descend (ht : Trace d h L J (link u z) (link v w))
    (hd : 0 < d) (hdr : d < r) (hL : Shape d r L)
    (hz : r < z.order) (hu : u.order ≤ d) (hv : v.order ≤ d) (ho : z.order = w.order) :
    Trace d h L J z w := by
  obtain ⟨hf, he⟩ := ht.frame hd (hdr.trans hz).le hu hv ho
  rw [hL.above _ hz, zero_mul] at he
  have hf' := near_succ.mpr ⟨hf, he⟩
  have hy := near_tail hf' ho ht.near
  refine ⟨ho, hy, ?_⟩
  intro i hi
  have hm := ht.high i hi
  rwa [link_first hf' ho hy, map_add, deriv_part_small hi hu hv, zero_add] at hm

end StanleyM3.HighCol
