module
public import StanleyM3.Disjoint.AffineComb

/-! Recover the initial varying path product to precision d+e even
when k+e crosses the half-order threshold. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

theorem markAt_origin (hi : 2*i < x.order) :
    (markAt x i).coeff 0 = if Present x i then 1 else 0 := by
  have hh : layer (E x i) 0 = if Present x i then 1 else 0 := by
    rw [convolution x hi,layer,map_sum,finsetSum_coeff,sum_eq_single_of_mem 0 (by simp)]
    · rw [Nat.sub_zero,P_zero,mul_one]; exact K_constant ..
    intro j hj hj'
    change layer (_ * _) _ = _
    rw [layer_product_pure _ (layer_pure ..),ite_eq_right (by omega)]
  rw [markAt,geom_coeff,hh]; split <;> simp

theorem Alpha.close_Q (q : Alpha a m s c k l h u v) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close k (geom x.Q) (geom y.Q) :=
  geom_Q ((q.maximal _ hx).trans (q.maximal _ hy).symm)
    (geom_close (fun _ hj => q.common _ hj _ hx _ hy))

theorem Record.initial_route (hb : r.b = k) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    route x (r.b-r.d) = route y (r.b-r.d) := by
  have hs := q.failure.before.upper.same hx hy ((q.maximal _ hx).trans (q.maximal _ hy).symm)
  exact hs.route_eq (by have := (r.cut _ hx).2.2.1; omega)
    (by rw [q.maximal _ hx]; have := r.half; omega)

theorem Record.initial_plug (hb : r.b = k) (hx : x ∈ l+h) (hz : z ∈ l+h) :
    Path.plug (route z (r.b-r.d)) (link (r.seg x) (Path.lower x r.b)) = x := by
  rw [Record.initial_route hb hz hx,← (r.segment_eq hx).2.1]
  exact (r.cut _ hx).1.spec.2

theorem Record.initial_span (hb : r.b = k) (hz : z ∈ l+h) :
    span (route z (r.b-r.d)) + r.d = k := by
  rw [(r.cut _ hz).1.spec.1,Nat.sub_add_cancel r.size,hb]

def localMarks (r : Record q) (z : RTree) : Conv.Rows :=
  PowerSeries.mk fun i => markAt (Path.lower z r.b) i

namespace Record.Next
variable (n₀ : r.Next e)
include n₀

theorem localMarks_binary (hz : z ∈ l+h) : Conv.Binary e (localMarks r z) := by
  intro j hj
  rw [localMarks,PowerSeries.coeff_mk,markAt_origin (by rw [r.lower_order hz]; have := n₀.inner;omega)]
  split <;> simp

theorem lower_mark (hb : r.b = k) (hx : x ∈ l+h) (hy : y ∈ l+h) (hj : j < e) :
    markAt (Path.lower x r.b) j = markAt (Path.lower y r.b) j := by
  have he := n₀.bounded
  have ht := r.corrected_common (Trail.initial (strong := false) r hb) (n₀.earlier j hj)
    (by omega) (by have := n₀.inner;omega) _ hx _ hy
  simpa [Record.corrected,Record.defect,show j ≠ r.geo by omega] using ht

theorem convpath (hb : r.b = k) (hz : z ∈ l+h)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hj : j < e) :
    r.B j x - r.B j y =
      PowerSeries.coeff j (Conv.kernel (route z (r.b-r.d)) *
        Conv.tail k (geom x.Q - geom y.Q)) + (r.L x - r.L y) * PowerSeries.coeff j (localMarks r z) := by
  have hxy := (q.maximal _ hx).trans (q.maximal _ hy).symm
  have ho := (r.order hx).trans (r.order hy).symm
  have hp := (r.lower_order hx).trans (r.lower_order hy).symm
  have hs := Record.initial_span hb hz
  have hh : span (route z (r.b-r.d)) + (r.seg x).order < (Path.lower x r.b).order-j := by
    rw [r.order hx,r.lower_order hx]
    have := n₀.bounded
    have := r.geo_lt
    have := r.size
    have := (Nat.mul_le_mul_right k q.three).trans_lt q.narrow
    omega
  have he := Conv.host _ ho hp hh (n₀.lower_mark hb hx hy hj)
  rw [Record.initial_plug hb hx hz,Record.initial_plug hb hy hz,r.order hx,hs,← geom_sub hxy,
    Conv.tail_mul _ (q.close_Q hx hy),n₀.lower_mark hb hx hz hj] at he
  rw [localMarks,PowerSeries.coeff_mk,Record.L,Record.L,r.current_path hx,r.current_path hy,
    pathProd,pathProd,Path.product,Path.product,Record.initial_route hb hx hz,
    Record.initial_route hb hy hz,← mul_sub,Record.B,Record.B]
  rw [show r.b + j = k+j by rw [hb]]
  exact he

/-- Lemma affpath, for any set of marks containing the k+j columns
strictly before the next record. -/
theorem affpath (hb : r.b = k) {S : Finset ℕ}
    (hs : ∀ j < e, a-(r.b+j) ∈ S) :
    ∃ L, Generated (l+h) (fun x => geom x.Q) S deriv L ∧
      ∀ x ∈ l+h, Close (r.d+e) (L x) (r.L x) := by
  obtain ⟨z,hz⟩ := q.exists_left
  have hz' : z ∈ l+h := by simp [hz]
  refine Conv.affine (D := r.B) _ ⟨z,hz'⟩ n₀.pos (n₀.localMarks_binary hz') ?_ ?_
    (fun _ hx _ hy => q.close_Q hx hy) (fun _ hx _ hy _ hj => n₀.convpath hb hz' hx hy hj)
    (Record.initial_span hb hz')
  · rw [localMarks,PowerSeries.coeff_mk,markAt_zero]
  intro j hj
  refine (Generated.slope _ (hs j hj)).congr fun x hx => ?_
  rw [Record.B,markAt,E,q.maximal _ hx]; rfl

end Record.Next
end StanleyM3.Disjoint
