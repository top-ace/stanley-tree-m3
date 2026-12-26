module
public import StanleyM3.Cross.Return

/-! Exact derivative difference at a reached position. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)
variable (p₀ : Reach a m s c k w H J d e δ l h u v x y W P)

theorem tree_size (hδ : 0<δ) : ∃ z : RTree,z.order=δ := by
  refine ⟨node (Multiset.replicate (δ-1) (node 0)),?_⟩
  rw [order_node,total,Multiset.map_replicate,Multiset.sum_replicate,smul_eq_mul,
    order_node,total]
  simp [Nat.sub_add_cancel hδ]

include p₀

theorem Reach.lift_delta (i : Fin m) (hs : z.order=δ) (ht : z'.order=δ)
    (he : E (lower (x i) J) δ - E (lower (y i) J) δ = z.Q-z'.Q) :
    slope (a-J-δ) (x i)-slope (a-J-δ) (y i) =
      layer ((x i).P-(y i).P) (J+δ) +
      ((plug (route (x i) J) z).Q-(plug (route (x i) J) z').Q) := by
  have hb := p₀.beyond
  have hx := p₀.present_J _ (p₀.left_mem i)
  have hy := p₀.present_J _ (p₀.right_mem i)
  have hr := (p₀.same_J i).route_eq le_rfl (p₀.half_J.le.trans_eq (p₀.left_order i).symm)
  have hk := p₀.endpoint
  have hp := p₀.positive
  rw [E_eq (p₀.left_below i),E_eq (p₀.right_below i)] at he
  have h₁ := plug_delta (r:=a-J-δ) (L:=route (x i) J) (z:=lower (x i) J)
    (z':=lower (y i) J) (u:=z) (t:=z') (by omega) (by rw [p₀.left_below];omega)
    (fun v hv => (p₀.side_bound (p₀.left_mem i) v hv).trans (by omega))
    (by rw [p₀.left_below];omega) ((p₀.left_below i).trans (p₀.right_below i).symm)
    (hs.trans ht.symm) he
    (by rw [hx.spec.1,hs];exact (p₀.below_pair i).mono (p₀.limit i))
    (by rw [hx.spec.1,hs,p₀.left_below];omega) (by rw [hx.spec.1];omega)
  have hy' : plug (route (x i) J) (lower (y i) J)=y i := by rw [hr,hy.spec.2]
  rw [hx.spec.2,hy',hx.spec.1,hs,← layer_sub] at h₁
  exact h₁

theorem Reach.local_eq (i : Fin m) (hs : SameThrough (lower (x i) J) (lower (y i) J) δ) :
    E (lower (x i) J) δ = E (lower (y i) J) δ := by
  have hj := p₀.limit i
  have hk := p₀.endpoint
  have hp := p₀.positive
  have hh : 2*δ < (lower (x i) J).order := by rw [p₀.left_below];exact p₀.lower_half
  exact (marks_through hs.order hh).mpr ⟨hs,(p₀.below_pair i).mono (by omega)⟩ δ le_rfl

theorem Reach.matched (i : Fin m) (hs : SameThrough (lower (x i) J) (lower (y i) J) δ) :
    slope (a-J-δ) (x i)-slope (a-J-δ) (y i) = layer ((x i).P-(y i).P) (J+δ) := by
  obtain ⟨z,hz⟩ := tree_size p₀.distance
  simpa only [sub_self,add_zero] using p₀.lift_delta i hz hz (by rw [p₀.local_eq i hs,sub_self,sub_self])

theorem Reach.matched_prec (i : Fin m) (hs : SameThrough (lower (x i) J) (lower (y i) J) δ) :
    Agree (orders x y i) (slope (a-J-δ) (x i)) (slope (a-J-δ) (y i)) := by
  rw [← agree_sub,p₀.matched i hs]
  rcases (p₀.limit i).eq_or_lt with e|e
  · rw [← e]
    exact (Pairing.weight_pure (layer_pure _ _)).low
  rw [layers_agree (agree_sub.mpr (p₀.diagonal_low i)) e]
  exact Agree.refl _ _

theorem Reach.matched_eq (i : Fin m) (hs : SameThrough (lower (x i) J) (lower (y i) J) δ)
    (hd : J+δ < orders x y i) :
    slope (a-J-δ) (x i)=slope (a-J-δ) (y i) := by
  rw [← sub_eq_zero,p₀.matched i hs,layers_agree (agree_sub.mpr (p₀.diagonal_low i)) hd]


theorem Reach.unpaired (i : Fin m) (hc : Known l h J (δ-1))
    (h₀ : ∀ z ∈ l+h,Present (lower z J) δ) :
    slope (a-J-δ) (x i)-slope (a-J-δ) (y i) = layer ((x i).P-(y i).P) (J+δ) +
      ((plug (route (x i) J) (underneath J δ (x i))).Q -
        (plug (route (x i) J) (underneath J δ (y i))).Q) := by
  have hh := p₀.limit i
  have hk := p₀.endpoint
  have hp := p₀.positive
  have hx := h₀ _ (p₀.left_mem i)
  have hy := h₀ _ (p₀.right_mem i)
  apply p₀.lift_delta i (hx.upper_order p₀.distance) (hy.upper_order p₀.distance)
  rw [(hc _ (p₀.left_mem i) _ (p₀.right_mem i)).first_eq p₀.distance
      (by rw [p₀.left_below];exact p₀.lower_half) ((p₀.below_pair i).mono (by omega)),
    p₀.below_pair i δ (by omega),sub_self,zero_add,extra,extra,
    ite_eq_left hx,ite_eq_left hy]

theorem Reach.unpaired_low (i : Fin m) (hc : Known l h J (δ-1))
    (h₀ : ∀ z ∈ l+h,Present (lower z J) δ) :
    Agree (d+δ) (slope (a-J-δ) (x i)-slope (a-J-δ) (y i))
      (product (x i) J*((underneath J δ (x i)).Q-(underneath J δ (y i)).Q)) := by
  have hh := p₀.limit i
  have hk := p₀.endpoint
  have hp := p₀.positive
  have hx := h₀ _ (p₀.left_mem i)
  have hy := h₀ _ (p₀.right_mem i)
  have he := (hc _ (p₀.left_mem i) _ (p₀.right_mem i)).first_eq p₀.distance
    (by rw [p₀.left_below];exact p₀.lower_half) ((p₀.below_pair i).mono (by omega))
  rw [p₀.below_pair i δ (by omega),sub_self,zero_add,extra,extra,
    ite_eq_left hx,ite_eq_left hy] at he
  have hs := (p₀.transfer (p₀.left_mem i) p₀.beyond).sub (p₀.transfer (p₀.right_mem i) p₀.beyond)
  rw [show product (y i) J=product (x i) J by rw [p₀.left_trunk,p₀.right_trunk],
    ← mul_sub,he] at hs
  exact hs

end StanleyM3.Cross
