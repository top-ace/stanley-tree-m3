module
public import StanleyM3.Three.Step

/-! Leading variation of the path product and its complementary
descendant. Both statements keep the variables independent. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a m s c k l h u v} {p z : Record q}


theorem route_agree (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.raw (routeProduct p.b x) (routeProduct p.b y) := by
  induction tr with
  | initial p he =>
    rw [route_segment hx p,route_segment hy p,routeProduct,Path.product,initial_path p he hx hy]
    exact (Agree.refl _ _).mul (p.raw_agree hx hy)
  | @step p z old adj hs ih =>
    have w : Step p z := ⟨old,adj,hs rfl⟩
    obtain ⟨C,_,hc⟩ := w.route_step
    rw [route_segment hx z,route_segment hy z,hc _ hx,hc _ hy]
    exact ((Agree.refl _ C).mul (ih.mono (z.raw_lt.le.trans w.descending))).mul
      (z.raw_agree hx hy)

theorem head_agree (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.d (routeProduct (p.b-p.d) x) (routeProduct (p.b-p.d) y) := by
  rcases initial_or_step tr with he|⟨z,w⟩
  · rw [routeProduct,routeProduct,Path.product,Path.product,initial_path p he hx hy]
    exact Agree.refl _ _
  obtain ⟨C,_,hc⟩ := w.route_step
  rw [hc _ hx,hc _ hy]
  exact (Agree.refl _ C).mul ((route_agree w.old hx hy).mono w.descending)

theorem prefix_mul (he : Agree (n+1) F G) (ha : Agree n A B) (hf : layer F 0 = 1) :
    layer (F*A) n - layer (G*B) n = layer A n - layer B n := by
  rw [← (he.mul (Agree.refl _ B)) n (Nat.lt_succ_self _),← StanleyM3.Path.layer_sub,← mul_sub,
    layer_right (agree_sub.mpr ha),hf,one_mul,StanleyM3.Path.layer_sub]

theorem route_lead (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    layer (routeProduct p.b x) p.raw - layer (routeProduct p.b y) p.raw =
      p.α x - p.α y := by
  rw [route_segment hx p,route_segment hy p]
  exact prefix_mul ((head_agree tr hx hy).mono p.raw_lt) (p.raw_agree hx hy) (route_zero ..)

theorem below_k (tr : Trail q true p) : p.raw < k := p.raw_lt.trans_le tr.small

theorem route_factor (p : Record q) (hx : x ∈ l+h) :
    Agree k x.P (routeProduct p.b x * (bottom p.b x).P) := by
  exact (remove_path (p.present hx)).mono
    (by rw [q.maximal x hx];have := p.half;have := p.lower;omega)

theorem bottom_agree (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.raw (bottom p.b x).P (bottom p.b y).P := by
  have he := (route_factor p hx).symm.trans
    ((show Agree k x.P y.P from fun _ hi => q.common _ hi x hx y hy).trans (route_factor p hy))
  have hh := (he.mono (below_k tr).le).trans
    ((route_agree tr hy hx).mul (Agree.refl _ _))
  rw [mul_comm,mul_comm (routeProduct ..)] at hh
  exact hh.cancel (off_start _)

theorem product_variation (h : Agree n F G) (g : Agree n A B)
    (hu : layer F 0 = 1) (hv : layer B 0 = 1) :
    layer (F*A) n - layer (G*B) n =
      (layer F n-layer G n)+(layer A n-layer B n) := by
  rw [← StanleyM3.Path.layer_sub,show F*A-G*B=(F-G)*B+F*(A-B) by ring,Connected.layer_add,
    layer_left (agree_sub.mpr h),layer_right (agree_sub.mpr g),hu,hv,mul_one,one_mul,
    StanleyM3.Path.layer_sub,StanleyM3.Path.layer_sub]

theorem bottom_lead (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    layer (bottom p.b x).P p.raw - layer (bottom p.b y).P p.raw =
      -(p.α x-p.α y) := by
  have he := product_variation (route_agree tr hx hy) (bottom_agree tr hx hy)
    (route_zero ..) (P_zero _)
  rw [← route_factor p hx _ (below_k tr),← route_factor p hy _ (below_k tr),
    show layer x.P p.raw = layer y.P p.raw from q.common _ (below_k tr) x hx y hy,sub_self,route_lead tr hx hy] at he
  linear_combination -he

end StanleyM3.Three

