module
public import StanleyM3.Disjoint.Older

/-! Moving a later mark through the current descendant. Only one level
of division is needed. All earlier hosts cost at least d+e. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k i j e b : ℕ} {l h u v : Multiset RTree} {x y w z : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

theorem mark_link (w y : RTree) (hw : w.order < i) (hi : i ≤ y.order) :
    Agree (w.order+y.order-i) (pderiv i (link w y).Q) (w.P * pderiv i y.Q) := by
  have he : pderiv i w.P = 0 := Connected.pderiv_of_degree (w.P_degree.trans hw)
  have hv : pderiv i (link w y).P = w.P * pderiv i y.Q := by
    rw [P_link,pderiv_mul,he,zero_mul,zero_add]
  rw [← hv,← order_link]
  intro j hj
  have hh := (link w y).order
  have hu := order_link w y
  have hq := Connected.pderiv_Q_below (link w y) hj (by omega)
  rwa [Nat.sub_sub_self (by omega : i ≤ (link w y).order)] at hq

theorem mark_through (p : List RTree) (w y : RTree) (hv : span p + w.order < i)
    (hi : i ≤ y.order) : Agree (w.order+y.order-i)
      (pderiv i (Path.plug p (link w y)).Q)
      (off (p++[w])*pderiv i y.Q) := by
  induction p with
  | nil =>
    simp only [span,zero_add] at hv
    simp only [Path.plug,List.nil_append,off,mul_one]
    exact mark_link w y hv hi
  | cons z p ih =>
    rw [span] at hv
    have he := order_plug p (link w y)
    rw [order_link] at he
    have ht := mark_link z (Path.plug p (link w y)) (by omega : z.order < i) (by omega)
    rw [Path.plug,List.cons_append,off,mul_assoc]
    exact (ht.mono (by omega)).trans ((Agree.refl _ _).mul (ih (by omega)))

theorem local_earlier (hx : 2*e < x.order) (hs : SameThrough x y (e-1))
    (hg : Close e (geom x.P) (geom y.P)) : termAt x e = termAt y e := by
  rw [termAt_eq,termAt_eq]
  refine sum_congr rfl fun i hi => ?_
  have ⟨hp,hb⟩ := mem_Ico.mp hi
  have hy := hs.order
  have hv := hs.present i (by omega)
  rw [pieceAt_eq _ hb.le (by omega),pieceAt_eq _ hb.le (by omega),propext hv]
  split
  · rename_i ha
    have hl := geom_close ((remove_path (hv.mpr ha)).mono (by omega : e ≤ x.order-i))
    have hr := geom_close ((remove_path ha).mono (by omega : e ≤ y.order-i))
    rw [map_mul,hs.product_eq (by omega : i ≤ e-1) (by omega)] at hl
    rw [map_mul] at hr
    have hc := ((hl.symm.trans hg).trans hr).cancel (by rw [geom_zero (product_zero ..)]; exact one_ne_zero)
    rw [hs.upper _ (by omega) hp (hv.mpr ha),leafAt,leafAt,hc.coeff (by omega)]
  rfl

theorem local_difference (hp : 0 < e) (hx : 2*e < x.order) (hs : SameThrough x y (e-1))
    (hg : Close e (geom x.P) (geom y.P)) : markAt x e - markAt y e =
      C (leafAt x e-leafAt y e)*X^e +
      ((if Present x e then geom (upper x e).Q else 0) -
        (if Present y e then geom (upper y e).Q else 0)) := by
  rw [markAt_eq x hp hx,markAt_eq y hp (by rw [← hs.order]; exact hx),
    local_earlier hx hs hg,map_sub]
  ring

namespace Record
variable (r : Record q)

/-- Exact local shift, including the potentially quadratic outer range. -/
theorem transfer (hx : x ∈ l+h) (hb : 2*r.b+e < a) :
    Agree (r.d+e) (E x (r.b+e))
      (Path.product x r.b * E (Path.lower x r.b) e) := by
  have hc := r.segment_eq hx
  let p := route x (r.b-r.d)
  have hp : span p + (r.seg x).order = r.b := by
    have ht := (r.present hx).spec.1
    rw [hc.1,span_append,span,span,add_zero] at ht
    exact ht
  have hv := mark_through p (r.seg x) (Path.lower x r.b)
    (i := a-(r.b+e)) (by omega) (by rw [r.lower_order hx]; omega)
  have he : Path.plug p (link (r.seg x) (Path.lower x r.b)) = x := by
    have hh := (r.present hx).spec.2
    rw [hc.1,plug_append] at hh
    exact hh
  rw [he,r.order hx,r.lower_order hx,show r.d+(a-r.b)-(a-(r.b+e))=r.d+e by omega] at hv
  rw [E,q.maximal _ hx,Path.product,hc.1,E,r.lower_order hx,Nat.sub_sub]
  exact hv

theorem transfer_geom (hx : x ∈ l+h) (hb : 2*r.b+e < a) :
    Close (r.d+e) (r.B e x) (r.L x * markAt (Path.lower x r.b) e) := by
  have hh := geom_close (r.transfer hx hb)
  rw [map_mul] at hh; exact hh

theorem local_common (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close r.geo (geom (Path.lower x r.b).P) (geom (Path.lower y r.b).P) :=
  lower_close q hx hy r.half (r.present hx) tr.geo_lt.le (r.current tr.prior hx hy).product

def defect (e : ℕ) (x : RTree) : Series :=
  if e = r.geo then C (r.γ x)*X^e else 0

def corrected (e : ℕ) (x : RTree) : Series := markAt (Path.lower x r.b) e + r.defect e x

theorem defect_diff (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) (he : e ≤ r.geo) :
    C (leafAt (Path.lower x r.b) e - leafAt (Path.lower y r.b) e) * X^e =
      r.defect e y - r.defect e x := by
  unfold defect leafAt
  rcases he.eq_or_lt with rfl|he
  · rw [Record.lower_leading tr hx hy,ite_eq_left rfl,ite_eq_left rfl,map_neg,map_sub]
    ring
  rw [ite_eq_right he.ne,ite_eq_right he.ne,(r.local_common tr hx hy).coeff he,sub_self,
    map_zero,zero_mul,sub_zero]

end Record

namespace Record
variable (r : Record q)

def Quiet (e : ℕ) := ∀ i ≤ e, Common (l+h) (fun x => Path.code (Path.lower x r.b) i)

theorem corrected_transfer (hx : x ∈ l+h) (hb : 2*r.b+e < a) :
    Close (r.d+e) (r.B e x) (r.L x * (r.corrected e x - r.defect e x)) := by
  rw [corrected,add_sub_cancel_right]
  exact r.transfer_geom hx hb

theorem local_same (hs : r.Quiet e) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    SameThrough (Path.lower x r.b) (Path.lower y r.b) e :=
  (sameThrough_iff ((r.lower_order hx).trans (r.lower_order hy).symm)).mpr
    fun i hi _ => hs i hi _ hx _ hy

theorem corrected_common (tr : Trail q strong r) (hs : r.Quiet e)
    (he : e ≤ r.geo) (hb : 2*e < a-r.b) :
    Common (l+h) (r.corrected e) := by
  intro x hx y hy
  have hv := r.local_same hs hx hy
  rcases e.eq_zero_or_pos with rfl|hp
  · have hh := r.positive
    simp [corrected,markAt_zero,defect,hh.ne]
  have hg := local_difference hp (by rw [r.lower_order hx]; exact hb)
    (hv.mono (Nat.sub_le _ 1)) ((r.local_common tr hx hy).mono he)
  rw [r.defect_diff tr hx hy he,propext (hv.present e le_rfl)] at hg
  have hu : (if Present (Path.lower y r.b) e then geom (upper (Path.lower x r.b) e).Q else 0) =
      if Present (Path.lower y r.b) e then geom (upper (Path.lower y r.b) e).Q else 0 := by
    split
    · rename_i ha
      rw [hv.upper e le_rfl hp ((hv.present e le_rfl).mpr ha)]
    rfl
  rw [hu,sub_self,add_zero] at hg
  rw [corrected,corrected]
  linear_combination hg

theorem next_or_quiet (hb : 2*r.geo < a-r.b) :
    (∃ e, r.Next e) ∨ r.Quiet r.geo := by
  by_cases he : r.Quiet r.geo
  · exact .inr he
  unfold Quiet at he
  push Not at he
  let e := Nat.find he
  obtain ⟨he₁,he₂⟩ := Nat.find_spec he
  change e ≤ r.geo at he₁
  refine .inl ⟨e,?_,he₁,by omega,?_,he₂⟩
  · by_contra! hh
    apply he₂
    rw [show Nat.find he = 0 from Nat.eq_zero_of_le_zero hh]
    exact fun x hx y hy => by simp [Path.code,present_zero,upper]
  exact fun j hj => not_not.mp fun hn => Nat.find_min he hj ⟨by omega,hn⟩

end Record

namespace Record.Next
variable (n : r.Next e)
include n

theorem corrected_difference (tr : Trail q strong r) (hb : 2*r.b+e < a)
    (hx : x ∈ l+h) (hy : y ∈ l+h) :
    r.corrected e x - r.corrected e y = geom (r.new e x).P - geom (r.new e y).P := by
  have hv := n.actual (by omega) hx
  have hw := n.actual (by omega) hy
  have hg := local_difference n.pos (by rw [r.lower_order hx]; exact n.inner)
    (n.through hx hy) ((r.local_common tr hx hy).mono n.bounded)
  rw [r.defect_diff tr hx hy n.bounded,ite_eq_left hv,ite_eq_left hw,
    geom_sub ((hv.upper_order n.pos).trans (hw.upper_order n.pos).symm)] at hg
  rw [Record.corrected,Record.corrected,Record.new,Record.new]
  linear_combination hg

theorem corrected_zero (hb : 2*r.b+e < a) (hx : x ∈ l+h) : (r.corrected e x).coeff 0 = 1 := by
  have hv := n.actual (by omega) hx
  have hh := n.pos
  have hh' : layer (E (Path.lower x r.b) e) 0 = 1 := by
    have hu := convolution (Path.lower x r.b) (j := e) (by rw [r.lower_order hx]; exact n.inner)
    rw [hu,layer,map_sum,finsetSum_coeff,sum_eq_single_of_mem 0 (by simp)]
    · rw [Nat.sub_zero,P_zero,mul_one]
      exact (K_constant _ _).trans (ite_eq_left hv)
    intro j hj hj'
    change layer (_ * _) _ = _
    rw [layer_product_pure _ (layer_pure ..),ite_eq_right (by omega)]
  rw [Record.corrected,coeff_add,markAt,geom_zero hh',Record.defect]
  split
  · rw [coeff_C_mul_X_pow,ite_eq_right hh.ne,add_zero]
  rw [coeff_zero,add_zero]

theorem earlier (j : ℕ) (hj : j < e) : r.Quiet j :=
  fun _ hi => n.before _ (hi.trans_lt hj)

end Record.Next


end StanleyM3.Disjoint
