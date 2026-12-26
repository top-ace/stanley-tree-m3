module
public import StanleyM3.Disjoint.Order

/-! Geometric agreement of ordered paths. Completion of an unmarked
component depends only on its order, which transports agreement through
a varying string of frames. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial RTree M3 StanleyM3.Path HFT.High
variable {a m s c k b d i j e n : ℕ} {l h u v : Multiset RTree} {x y w z : RTree}
variable {p p' p₁ p₂ : List RTree}

theorem geom_U (ho : x.order = y.order) : geom x.U = geom y.U := by
  rw [U,U,geom_pure (complete_pure x.order x.P),geom_pure (complete_pure y.order y.P)]
  change C (barR x.U) * X^x.order = C (barR y.U) * X^y.order
  rw [same_bar_U ho,ho]

theorem geom_sub (ho : x.order = y.order) :
    geom x.Q - geom y.Q = geom x.P - geom y.P := by
  rw [Q_eq,Q_eq,map_add,map_add,geom_U ho,add_sub_add_right_eq_sub]

theorem geom_Q (ho : x.order = y.order) (hc : Close n (geom x.P) (geom y.P)) :
    Close n (geom x.Q) (geom y.Q) := by
  rw [Close,geom_sub ho]; exact hc

theorem geom_plug (p : List RTree) (ho : x.order = y.order) :
    geom (Path.plug p x).Q - geom (Path.plug p y).Q = geom (off p)*(geom x.P-geom y.P) := by
  induction p with
  | nil => rw [Path.plug,Path.plug,geom_sub ho,off,map_one,one_mul]
  | cons w p ih =>
    rw [geom_sub (by rw [order_plug,order_plug,ho]),Path.plug,Path.plug,P_link,P_link,
      map_mul,map_mul,← mul_sub,ih,off,map_mul,mul_assoc]

/-- Agreement of the off-path product and of every upper tree obtained
by appending a final frame. -/
structure Similar (n : ℕ) (p p' : List RTree) : Prop where
  order : span p = span p'
  product : Close n (geom (off p)) (geom (off p'))
  plug : ∀ {x y : RTree}, x.order = y.order → Close n (geom x.P) (geom y.P) →
    Close n (geom (Path.plug p x).Q) (geom (Path.plug p' y).Q)

namespace Similar

theorem refl (n : ℕ) (p : List RTree) : Similar n p p := by
  refine ⟨rfl,Close.refl ..,fun hxy hc => ?_⟩
  rw [Close,geom_plug _ hxy]
  exact dvd_mul_of_dvd_right hc _

theorem mono (h : Similar n p p') (hi : i ≤ n) : Similar i p p' := by
  refine ⟨h.order,h.product.mono hi,fun {x y} ho hc => ?_⟩
  exact ((refl i p).plug ho hc).trans ((h.plug (x := y) rfl (Close.refl ..)).mono hi)

theorem append (h : Similar n p p') (h' : Similar n p₁ p₂) :
    Similar n (p++p₁) (p'++p₂) := by
  refine ⟨by rw [span_append,span_append,h.order,h'.order],?_,?_⟩
  · rw [off_append,off_append,map_mul,map_mul]
    exact h.product.mul h'.product
  intro x y ho hc
  rw [plug_append,plug_append]
  have hs : (Path.plug p₁ x).order = (Path.plug p₂ y).order := by rw [order_plug,order_plug,h'.order,ho]
  apply h.plug hs
  have he := h'.plug ho hc
  rwa [Close,geom_sub hs] at he

theorem single (ho : x.order = y.order) (hc : Close n (geom x.P) (geom y.P)) :
    Similar n [x] [y] := by
  refine ⟨by simp [span,ho],by simpa [off] using hc,?_⟩
  intro w z hh he
  apply geom_Q (by rw [order_plug,order_plug]; simp [span,ho,hh])
  simp only [Path.plug,P_link,map_mul]
  exact hc.mul (geom_Q hh he)

end Similar

variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

def Prior (r : Record q) (n : ℕ) :=
  ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i < r.b, Similar n (route x i) (route y i)

theorem Record.current (r : Record q) (hp : Prior r r.d) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Similar r.geo (route x r.b) (route y r.b) := by
  have he := hp _ hx _ hy (r.b-r.d) (r.cut _ hx).2.2.1
  rw [(r.segment_eq hx).1,(r.segment_eq hy).1]
  have hh := r.geo_agree hx hy
  rw [map_sub] at hh
  exact (he.mono r.geo_lt.le).append (Similar.single ((r.order hx).trans (r.order hy).symm) hh)

theorem Record.current_head (r : Record q) (hp : Prior r r.d)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hj : j ≤ r.b) :
    Similar r.geo (route x j) (route y j) := by
  rcases hj.eq_or_lt with rfl|hj
  · exact r.current hp hx hy
  exact (hp _ hx _ hy _ hj).mono r.geo_lt.le

theorem Record.Next.between (n : r.Next e) (hb : 2*(r.b+e) < a) (hp : Prior r r.d)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hj : j < r.b+e) :
    Similar r.geo (route x j) (route y j) := by
  by_cases he : j ≤ r.b
  · exact r.current_head hp hx hy he
  let d := j-r.b
  have hd : r.b+d = j := Nat.add_sub_of_le (by omega)
  have hs := n.through hx hy
  by_cases ht : Present (Path.lower x r.b) d
  · have ht' := (hs.present d (by omega)).mp ht
    have hr := hs.route_eq (by omega : d ≤ e-1) (by rw [r.lower_order hx]; omega)
    rw [← hd,(local_route (r.present hx) ht (by rw [q.maximal _ hx]; omega)).1,
      (local_route (r.present hy) ht' (by rw [q.maximal _ hy]; omega)).1,hr]
    exact (r.current hp hx hy).append (Similar.refl ..)
  have ht' := mt (hs.present d (by omega)).mpr ht
  have hn := mt (local_present (r.present hx) (j := d) (by rw [q.maximal _ hx]; omega)).mpr ht
  have hn' := mt (local_present (r.present hy) (j := d) (by rw [q.maximal _ hy]; omega)).mpr ht'
  rw [hd] at hn hn'
  simp only [route,dite_eq_right hn,dite_eq_right hn']
  exact Similar.refl ..

theorem Trail.prior (tr : Trail q strong r) : Prior r r.d := by
  induction tr with
  | initial r he =>
    intro x hx y hy j hj
    have hh := q.failure.before.upper.same hx hy ((q.maximal _ hx).trans (q.maximal _ hy).symm)
    rw [hh.route_eq (by omega : j ≤ k-1) (by rw [q.maximal _ hx]; have := q.half; omega)]
    exact Similar.refl ..
  | @step r t old adj _ ih =>
    have hpos := adj.pos
    have ht : r.b+(t.b-r.b) = t.b := by omega
    intro x hx y hy j hj
    exact (adj.between (by rw [ht]; exact t.half) ih hx hy (by rwa [ht])).mono
      ((Record.ordered (show r.b < t.b by omega)).trans adj.bounded)

end StanleyM3.Disjoint
