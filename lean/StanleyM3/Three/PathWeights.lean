module
public import StanleyM3.Three.RawEnd
public import StanleyM3.Pairing.Transfer

/-! Cutting the branch just above a segment gives all mark layers
before the first outer completion in one calculation. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_mul)
variable {q : Alpha a m s c k l h u v} {p z : Record q}


def routeProduct (b : ℕ) (x : RTree) := Path.product x b
def markRow (b : ℕ) (x : RTree) := E x b
def segmentP (p : Record q) (x : RTree) := (p.seg x).P
def bottom (b : ℕ) (x : RTree) := Path.lower x b

theorem route_zero (b : ℕ) (x : RTree) : layer (routeProduct b x) 0 = 1 := product_zero ..

theorem off_bound (P : List RTree) : (wt (off P)).natDegree ≤ Path.span P := by
  induction P with
  | nil => simp [off,Path.span]
  | cons x P ih =>
    rw [off,Path.span,map_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add x.P_degree.le ih)

theorem route_bound (hb : Present x b) : (wt (routeProduct b x)).natDegree ≤ b :=
  (off_bound _).trans_eq hb.spec.1

theorem off_single (x : RTree) : off [x] = x.P := by rw [off,off,mul_one]

theorem route_segment (hx : x ∈ l+h) (p : Record q) :
    routeProduct p.b x = routeProduct (p.b-p.d) x * segmentP p x := by
  rw [routeProduct,Path.product,(p.segment_eq hx).1,off_append,off_single]
  rfl

theorem through_segment (p : Record q) (hx : x ∈ l+h) :
    Agree (a-p.b+p.d) x.Q (routeProduct p.b x * (bottom p.b x).Q) := by
  have hh := remove_path (p.cut x hx).1
  have hb := p.half
  have hd := p.size
  rw [q.maximal x hx,(p.segment_eq hx).2.1,P_link,← mul_assoc,show a-(p.b-p.d)=a-p.b+p.d
    by omega] at hh
  rw [route_segment hx p]
  exact ((truncate_Q x).mono (by rw [q.maximal x hx]; omega)).trans hh

theorem return_mark (p : Record q) (hx : x ∈ l+h) (he : p.b+(p.b+e) < a) :
    Agree (p.d+e) (markRow (p.b+e) x) (routeProduct p.b x * E (bottom p.b x) e) := by
  have hz := (through_segment p hx).pd (a-(p.b+e))
  rw [pderiv_mul,Connected.pderiv_of_degree
    ((route_bound (p.present hx)).trans_lt (show p.b < a-(p.b+e) by omega)),
    zero_mul,zero_add] at hz
  rw [markRow,E_eq (q.maximal _ hx),E,show (bottom p.b x).order = a-p.b from p.lower_order hx,
    Nat.sub_sub]
  exact hz.mono (by omega)

theorem mark_route (p : Record q) (hx : x ∈ l+h) :
    Agree p.d (markRow p.b x) (routeProduct p.b x) := by
  have he := return_mark p hx (e := 0) (by have := p.half;omega)
  rwa [Nat.add_zero,Nat.add_zero,E_zero,mul_one] at he

end StanleyM3.Three

