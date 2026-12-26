module
public import StanleyM3.Triangle.Through

@[expose] public section
noncomputable section
namespace StanleyM3.Triangle
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint
open MvPolynomial (pderiv)
open scoped Classical
variable {a m s c k i j n r e g b z : ℕ} {l h u v T : Multiset RTree} {x y : RTree}
variable {w D : RTree → RTree} {M d : ℕ}

structure Host (T : Multiset RTree) (n r j : ℕ) (D : RTree → RTree) : Prop where
  left : Through T r n (fun x => deriv r (D x))
  right : Through T r n (fun x => deriv j (D x))
  mixed : Through T r n (fun x => Disjoint.mix r j (D x))

structure Step (T : Multiset RTree) (n r j M d : ℕ) (D w : RTree → RTree) : Prop where
  sizes : ∀ x∈T,(D x).order=M
  widths : ∀ x∈T,(w x).order=d
  small : d<r
  ordered : r≤j
  room : j≤M
  extra : n≤d+M-j
  anchor : ∃ x,∀ y∈T,Close n (geom (w y).P) (geom (w x).P)

variable (hs : Step T n r j M d D w)
include hs

theorem Step.mark {i : ℕ} (hi : r ≤ i) (_hi' : i ≤ j)
    (ht : Through T r n (fun x => deriv i (D x))) :
    Through T r n (fun x => geom (pderiv i (link (w x) (D x)).P)) := by
  obtain ⟨b,hb⟩ := hs.anchor
  apply (ht.times (B:=fun x => geom (w x).P) hb).congr
  intro x hx
  rw [ordinary_one _ _ ((hs.widths x hx).trans_lt (hs.small.trans_le hi)),map_mul]
  rfl

theorem Step.single {i : ℕ} (hi : r ≤ i) (hi' : i ≤ j)
    (ht : Through T r n (fun x => deriv i (D x))) :
    Through T r n (fun x => deriv i (link (w x) (D x))) := by
  apply (hs.mark hi hi' ht).change
  intro x hx
  rw [deriv,ordinary_one _ _ ((hs.widths x hx).trans_lt (hs.small.trans_le hi))]
  exact (geom_close (mark_link _ _ ((hs.widths x hx).trans_lt (hs.small.trans_le hi))
    ((hi'.trans hs.room).trans_eq (hs.sizes x hx).symm))).mono
    (by rw [hs.widths x hx,hs.sizes x hx]; have := hs.extra;omega)

theorem Step.two (ht : Host T n r j D) :
    Through T r n (fun x => geom (pderiv j (pderiv r (link (w x) (D x)).P))) := by
  obtain ⟨b,hb⟩ := hs.anchor
  apply (ht.mixed.times (B:=fun x => geom (w x).P) hb).congr
  intro x hx
  have hr := (hs.widths x hx).trans_lt hs.small
  rw [ordinary_two _ _ hr (hr.trans_le hs.ordered),map_mul]
  rfl

theorem Step.lift (ht : Host T n r j D) : Host T n r j (fun x => link (w x) (D x)) := by
  have ho (x) (hx : x∈T) : (link (w x) (D x)).order=d+M := by
    rw [order_link,hs.widths x hx,hs.sizes x hx]
  refine ⟨hs.single le_rfl hs.ordered ht.left,hs.single hs.ordered le_rfl ht.right,?_⟩
  have hr := hs.small
  have hj := hs.ordered
  rcases le_or_gt (r+j) (d+M) with ha|ha
  · let q := d+M-(r+j)
    apply ((hs.two ht).add (((hs.mark hj le_rfl ht.right).layer q).add
      (((hs.mark le_rfl hj ht.left).layer q).add ((hs.two ht).complete q)))).congr
    intro x hx
    rw [Disjoint.mix,double_host _ (by omega) (by omega) (by rw [ho x hx];exact ha),ho x hx,
      map_add,map_add,map_add]
  apply Through.common
  intro x hx y hy
  have hm : r ≤ d+M := by have := hs.room;omega
  rw [Disjoint.mix,Disjoint.mix,quadratic_zero (ho x hx) ha hm,quadratic_zero (ho y hy) ha hm]
  exact Close.refl ..

end StanleyM3.Triangle
