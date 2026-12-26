module
public import StanleyM3.Disjoint.Returns

/-! Geometric slopes at and above a record. All earlier marks have
common coefficients below d, including absent positions. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open scoped Classical
variable {a m s c k b d i j e n : ℕ} {l h u v : Multiset RTree} {x y w z : RTree}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

def markAt (x : RTree) (b : ℕ) : Series := geom (E x b)
def pieceAt (x : RTree) (b i : ℕ) := geom (Path.term x b i)
def termAt (x : RTree) (b : ℕ) := geom (earlier x b)
def leafAt (x : RTree) (i : ℕ) := (geom x.P).coeff i

theorem pieceAt_eq (x : RTree) (hi : i ≤ b) (hb : b < x.order) :
    pieceAt x b i = if Present x i then
      geom (upper x i).Q * (C (leafAt (Path.lower x i) (b-i)) * X^(b-i)) else 0 := by
  rw [pieceAt,term_eq_piece hi hb,piece]
  split
  · rw [map_mul,geom_layer]; rfl
  rw [map_zero]

theorem pieceAt_cost (x : RTree) (hi : i ≤ b) (hb : b < x.order) :
    X^(b-i) ∣ pieceAt x b i := by
  rw [pieceAt_eq x hi hb]
  split
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact dvd_zero _

theorem termAt_eq (x : RTree) (b : ℕ) : termAt x b = ∑ i ∈ Ico 1 b, pieceAt x b i := by
  rw [termAt,earlier,map_sum]; rfl

theorem markAt_eq (x : RTree) (hp : 0 < b) (hb : 2*b < x.order) :
    markAt x b = termAt x b + C (leafAt x b) * X^b +
      if Present x b then geom (upper x b).Q else 0 := by
  rw [markAt,firstmark x hp hb,map_add,map_add,geom_layer]
  by_cases ha : Present x b <;> simp [ha,termAt,leafAt]

theorem markAt_zero (x : RTree) : markAt x 0 = 1 := by rw [markAt,E_zero,map_one]

theorem Record.low_piece (r : Record q) (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hp : 0 < i) (hi : i < r.b) (hj : 2*j < a) (hij : i ≤ j) :
    Close r.d (pieceAt x j i) (pieceAt y j i) := by
  have hx' : j < x.order := by rw [q.maximal _ hx]; omega
  have hy' : j < y.order := by rw [q.maximal _ hy]; omega
  have ht : Present x i = Present y i := q.table.present q.maximal (by omega) _ hx _ hy
  by_cases hd : r.d ≤ j-i
  · exact Close.of_dvd (mono_dvd (pieceAt_cost x hij hx') hd)
      (mono_dvd (pieceAt_cost y hij hy') hd)
  rw [pieceAt_eq _ hij hx',pieceAt_eq _ hij hy',← ht]
  split
  · rename_i ha
    have hs := lower_close q hx hy (by omega) ha tr.small (tr.prior _ hx _ hy _ hi).product
    rw [leafAt,leafAt,hs.coeff (by omega)]
    exact (common_upper hx hy (by omega) ha hp
      (fun i hh => tr.prior _ hx _ hy _ (hh.trans_lt hi)) q).mul_right _
  exact Close.refl ..

theorem Record.earlier_common (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hj : j ≤ r.b) : Close r.d (termAt x j) (termAt y j) := by
  rw [termAt_eq,termAt_eq]
  have := r.half
  refine Close.sum _ fun i hi => ?_
  have ⟨h₁,h₂⟩ := mem_Ico.mp hi
  exact r.low_piece tr hx hy h₁ (by omega) (by omega) h₂.le

theorem Record.earlier_mark (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hj : j < r.b) : Close r.d (markAt x j) (markAt y j) := by
  rcases j.eq_zero_or_pos with rfl|hp
  · rw [markAt_zero,markAt_zero]; exact Close.refl ..
  have hh := r.half
  have hv : Present x j = Present y j := q.table.present q.maximal (by omega) _ hx _ hy
  rw [markAt_eq _ hp (by rw [q.maximal _ hx]; omega),
    markAt_eq _ hp (by rw [q.maximal _ hy]; omega),← hv]
  refine ((Record.earlier_common tr hx hy hj.le).add ?_).add ?_
  · by_cases he : j < r.d
    · have hc : leafAt x j = leafAt y j := by
        rw [leafAt,leafAt,geom_coeff,geom_coeff]
        exact congrArg HFT.High.barR (q.common j (he.trans_le tr.small) _ hx _ hy)
      rw [hc]; exact Close.refl ..
    exact Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  split
  · rename_i ha
    exact common_upper hx hy (by omega) ha hp
      (fun i hi => tr.prior _ hx _ hy _ (hi.trans_lt hj)) q
  exact Close.refl ..

namespace Record
variable (r : Record q)
abbrev L (x : RTree) := pathProd x r.b
abbrev Rseg (x : RTree) := geom (r.seg x).P
abbrev slope (x : RTree) := markAt x r.b
abbrev B (e : ℕ) (x : RTree) := markAt x (r.b+e)
end Record


namespace Record
variable (r : Record q)

theorem slope_eq (hx : x ∈ l+h) : r.slope x =
    termAt x r.b + C (leafAt x r.b) * X^r.b + geom (upper x r.b).Q := by
  rw [slope,markAt_eq _ r.b_pos (by rw [q.maximal _ hx]; exact r.half),ite_eq_left (r.present hx)]

theorem slope_difference (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close r.d (r.slope x - r.slope y) (r.L x - r.L y) := by
  have hh : Close r.d (termAt x r.b + C (leafAt x r.b) * X^r.b)
      (termAt y r.b + C (leafAt y r.b) * X^r.b) :=
    (earlier_common tr hx hy le_rfl).add
      (Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ r.size) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow _ r.size) _))
  have he := (current_return r tr.prior hx hy).mono (Nat.le_add_right r.d r.geo)
  rw [r.slope_eq hx,r.slope_eq hy,add_sub_add_comm,Close,add_sub_assoc]
  exact dvd_add hh (by rw [sub_sub_sub_comm]; exact he)

theorem slope_initial (hb : r.b = k) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    r.slope x - r.slope y =
      r.L x - r.L y + C (leafAt x k - leafAt y k) * X^k := by
  have hs := q.failure.before.upper.same hx hy ((q.maximal _ hx).trans (q.maximal _ hy).symm)
  have he : termAt x r.b = termAt y r.b :=
    congrArg geom (by rw [hb]; exact q.failure.common_earlier q.maximal _ hx _ hy)
  have hr := hs.route_eq (show r.b-r.d ≤ k-1 by have := (r.cut _ hx).2.2.1; omega)
    (by rw [q.maximal _ hx]; have := r.half; omega)
  have hu : geom (upper x r.b).Q - geom (upper y r.b).Q = r.L x - r.L y := by
    rw [(r.segment_eq hx).2.2.2,(r.segment_eq hy).2.2.2,hr,
      geom_plug _ ((r.order hx).trans (r.order hy).symm)]
    rw [L,L,r.current_path hx,r.current_path hy,mul_sub]
    rw [pathProd,pathProd,Path.product,Path.product,hr]
  rw [r.slope_eq hx,r.slope_eq hy,he,add_sub_add_comm,add_sub_add_left_eq_sub,hu,
    map_sub,sub_mul,add_comm]
  rw [hb]

theorem slope_agree (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close r.geo (r.slope x) (r.slope y) := by
  have he : Close r.geo (r.L x) (r.L y) := (r.current tr.prior hx hy).product
  exact ((r.slope_difference tr hx hy).mono r.geo_lt.le).dvd he

theorem slope_contact (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : r.seg x ≠ r.seg y) : ¬Close (r.d-1) (r.slope x) (r.slope y) := by
  intro hh
  have he : Close (r.d-1) (r.L x) (r.L y) :=
    ((r.slope_difference tr hx hy).symm.mono (Nat.sub_le ..)).dvd hh
  have hp : Close r.d (pathProd x (r.b-r.d)) (pathProd y (r.b-r.d)) :=
    (tr.prior _ hx _ hy _ (r.cut _ hx).2.2.1).product
  rw [L,L,r.current_path hx,r.current_path hy] at he
  apply r.geo_diff hx hy hn
  rw [map_sub]
  exact he.left_cancel (hp.mono (Nat.sub_le ..)) (by rw [path_zero]; exact one_ne_zero)

end Record


end StanleyM3.Disjoint
