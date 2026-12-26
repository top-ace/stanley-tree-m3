module
public import StanleyM3.Disjoint.Slopes

/-! The sole possible varying correction at a later record comes from
the immediately preceding varying segment, and only at equality of
the spacing bound. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open scoped Classical
variable {a m s c k i e : ℕ} {l h u v : Multiset RTree} {x y z : RTree}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

def Record.correction (r : Record q) (e : ℕ) (z : RTree) : Series :=
  if e=r.geo then -geom (upper z r.b).Q else 0

namespace Record.Next
variable (n : r.Next e)
include n

theorem spacing (ht : t.b=r.b+e) : t.d ≤ e ∧ t.d + t.geo ≤ t.b := by
  have hh := n.pos
  have hg := n.bounded
  have := r.geo_lt
  have := r.size
  have := t.geo_lt
  have := Record.ordered (r := r) (t := t) (by omega)
  omega

theorem earlier_piece (ht : t.b=r.b+e) (tr : Trail q strong r)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ∈ Ico 1 t.b) (hne : i ≠ r.b) :
    Close (t.d+t.geo) (pieceAt x t.b i) (pieceAt y t.b i) := by
  obtain ⟨hi,hb⟩ := mem_Ico.mp hi
  have hp := t.half
  have hx' : t.b < x.order := by rw [q.maximal _ hx]; omega
  have hy' : t.b < y.order := by rw [q.maximal _ hy]; omega
  have he := n.bounded
  have hs := (n.spacing ht).1
  have hg := t.geo_lt
  have hh := r.geo_lt
  by_cases hv : Present x i
  · rcases lt_or_gt_of_ne hne with hl|hl
    · have hi' : i ≤ r.b-r.d := le_of_not_gt fun hn => (r.cut _ hx).2.2.2 i hn hl hv
      exact Close.of_dvd (mono_dvd (pieceAt_cost x hb.le hx') (by omega))
        (mono_dvd (pieceAt_cost y hb.le hy') (by omega))
    have hv' : Present y i := (show Present x i = Present y i from
      q.table.present q.maximal (by omega) x hx y hy).mp hv
    have hd : i ≤ t.b-t.d := le_of_not_gt fun hn => (t.cut _ hx).2.2.2 i hn hb hv
    have hσ (j : ℕ) (hj : j ≤ i) : Similar r.geo (route x j) (route y j) :=
      n.between (by omega) tr.prior hx hy (by omega)
    have hh' := lower_close q hx hy (by omega) hv tr.geo_lt.le (hσ i le_rfl).product
    have hu := common_upper hx hy (by omega) hv hi hσ q
    rw [pieceAt_eq _ hb.le hx',pieceAt_eq _ hb.le hy',ite_eq_left hv,ite_eq_left hv',
      leafAt,leafAt,hh'.coeff (by omega)]
    exact (hu.times (dvd_mul_left (X^(t.b-i)) _)).mono (by omega)
  have hv' : ¬Present y i := by
    rw [show Present y i = Present x i from q.table.present q.maximal (by omega) _ hy _ hx]
    exact hv
  rw [pieceAt_eq _ hb.le hx',pieceAt_eq _ hb.le hy',ite_eq_right hv,ite_eq_right hv']
  exact Close.refl ..

theorem prior_piece (ht : t.b=r.b+e) (tr : Trail q strong r)
    (hx : x ∈ l+h) (hz : z ∈ l+h) :
    Close (t.d+t.geo) (pieceAt x t.b r.b)
      (geom (upper z r.b).Q * (C (leafAt (Path.lower x r.b) e) * X^e)) := by
  have he := n.pos
  have hf := t.half
  have hg := t.geo_lt
  have := n.bounded
  have := (n.spacing ht).1
  have hu := common_upper hx hz r.half (r.present hx) r.b_pos
    (fun _ hi => r.current_head tr.prior hx hz hi) q
  rw [pieceAt_eq _ (by omega) (by rw [q.maximal _ hx]; omega),ite_eq_left (r.present hx),
    show t.b-r.b=e by omega]
  exact (hu.times (dvd_mul_left (X^e) _)).mono (by omega)

theorem prior_diff (ht : t.b=r.b+e) (tr : Trail q strong r)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hz : z ∈ l+h) :
    Close (t.d+t.geo) (pieceAt x t.b r.b - pieceAt y t.b r.b)
      (C (r.γ x-r.γ y) * X^e * r.correction e z) := by
  have he := (n.prior_piece ht tr hx hz).sub (n.prior_piece ht tr hy hz)
  have hh : geom (upper z r.b).Q * (C (leafAt (Path.lower x r.b) e) * X^e) -
      geom (upper z r.b).Q * (C (leafAt (Path.lower y r.b) e) * X^e) =
      C (r.γ x-r.γ y) * X^e * r.correction e z := by
    rw [← mul_sub,← sub_mul,← map_sub,correction,leafAt,leafAt]
    rcases n.bounded.eq_or_lt with h|h
    · rw [ite_eq_left h,h,Record.lower_leading tr hx hy,map_neg]; ring
    have hv := lower_close q hx hy r.half (r.present hx) tr.geo_lt.le
      (r.current tr.prior hx hy).product
    rw [ite_eq_right h.ne,hv.coeff h,sub_self,map_zero,zero_mul,mul_zero,mul_zero]
  rwa [← hh]

end Record.Next

namespace Record.Next
variable (n : r.Next e)
include n

theorem term_diff (ht : t.b=r.b+e) (tr : Trail q strong r)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hz : z ∈ l+h) :
    Close (t.d+t.geo) (termAt x t.b - termAt y t.b)
      (C (r.γ x-r.γ y) * X^e * r.correction e z) := by
  have hm : r.b ∈ Ico 1 t.b := mem_Ico.mpr ⟨r.b_pos,by have := n.pos; omega⟩
  have he := Close.sum ((Ico 1 t.b).erase r.b) (f := pieceAt x t.b) (g := pieceAt y t.b)
    (fun _ hi => n.earlier_piece ht tr hx hy (mem_erase.mp hi).2 (mem_erase.mp hi).1)
  rw [termAt_eq,termAt_eq,← add_sum_erase _ _ hm,← add_sum_erase _ (pieceAt y t.b) hm,
    add_sub_add_comm,Close,add_sub_right_comm]
  exact dvd_add (n.prior_diff ht tr hx hy hz) he

/-- Equation (alphaE), with a freely chosen reference row z. -/
theorem slope_later (ht : t.b=r.b+e) (tr : Trail q strong r)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hz : z ∈ l+h) :
    Close (t.d+t.geo) (t.slope x - t.slope y)
      (t.L x - t.L y + C (r.γ x-r.γ y) * X^e * r.correction e z) := by
  have hp : Prior t t.d := by
    intro w hw z hz i hi
    exact (n.between (by rw [← ht]; exact t.half) tr.prior hw hz (by omega)).mono
      ((n.spacing ht).1.trans n.bounded)
  have hc := current_return t hp hx hy
  have hh : Close (t.d+t.geo) (C (leafAt x t.b)*X^t.b) (C (leafAt y t.b)*X^t.b) :=
    Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (n.spacing ht).2) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (n.spacing ht).2) _)
  have he := n.term_diff ht tr hx hy hz
  rw [t.slope_eq hx,t.slope_eq hy,add_sub_add_comm,add_sub_add_comm,add_comm _ (geom _ - geom _)]
  have hu : Close (t.d+t.geo) (geom (upper x t.b).Q - geom (upper y t.b).Q)
      (t.L x - t.L y) := by
    rw [Close,sub_sub_sub_comm]; exact hc
  apply hu.add
  rw [Close,add_sub_right_comm]
  exact dvd_add he hh

end Record.Next


end StanleyM3.Disjoint
