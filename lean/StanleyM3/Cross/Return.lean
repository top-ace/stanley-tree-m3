module
public import StanleyM3.Cross.Under

/-! Reattach the known path above a varying upper tree. Only the root
can use the last omitted layer. This proof uses no half-order condition
on the mark at the top of the original branch. -/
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

theorem link_slope {u : RTree} (hp : 0<r) (hr : r ≤ z.order) (hu : u.order ≤ r)
    (hn : (link u z).order-r=n) :
    slope r (link u z) = layer (link u z).P n + u.P*slope r z +
      complete n (u.P*slope r z) := by
  have h₀ := Connected.pderiv_Q (link u z) (j:=n)
    (by rw [order_link] at hn ⊢;omega)
  have he : (link u z).order-n=r := by rw [order_link] at hn ⊢;omega
  rw [he,P_link,pderiv_mul,Connected.pderiv_of_degree (u.P_degree.trans_le hu),
    zero_mul,zero_add] at h₀
  rw [slope,P_link];exact h₀

theorem link_difference {u z v s t : RTree}
    (hp : 0<r) (hr : r ≤ z.order) (hu : u.order ≤ r)
    (hn : z.order-r=s.order) (hv : z.order=v.order) (ht : s.order=t.order)
    (he : slope r z-slope r v=s.Q-t.Q) :
    slope r (link u z)-slope r (link u v) =
      layer (link u z).P (u.order+s.order)-layer (link u v).P (u.order+s.order)
        + ((link u s).Q-(link u t).Q) := by
  rw [link_slope hp hr hu (show (link u z).order-r=u.order+s.order by rw [order_link];omega),
    link_slope hp (hr.trans_eq hv) hu (show (link u v).order-r=u.order+s.order by rw [order_link];omega),
    Q_eq (link u s),Q_eq (link u t),U,U,order_link,order_link,← ht,P_link u s,P_link u t]
  have h₀ : u.P*slope r z-u.P*slope r v=u.P*s.Q-u.P*t.Q := by
    rw [← mul_sub,← mul_sub,he]
  have h₁ := congrArg (complete (u.order+s.order)) h₀
  have hs (F G : R) : complete (u.order+s.order) (F-G) =
      complete (u.order+s.order) F-complete (u.order+s.order) G := by
    simp [complete,layer,mul_sub,sum_sub_distrib]
  rw [hs,hs] at h₁
  linear_combination h₀+h₁

theorem plug_delta {u t : RTree} {L : List RTree}
    (hp : 0<r) (hr : r ≤ z.order) (hu : ∀ v ∈ L, v.order ≤ r)
    (hn : z.order-r=u.order) (hv : z.order=z'.order) (ht : u.order=t.order)
    (he : slope r z-slope r z'=u.Q-t.Q)
    (hnear : Agree (span L+u.order) z.P z'.P) (hl : span L+u.order ≤ z.order)
    (hl' : 0 < span L) :
    slope r (plug L z)-slope r (plug L z') =
      layer (plug L z).P (span L+u.order)-layer (plug L z').P (span L+u.order)
        + ((plug L u).Q-(plug L t).Q) := by
  induction L with
  | nil => simp [span] at hl'
  | cons v L ih =>
    rw [span] at hl hnear ⊢
    have hv' := v.order_pos
    have h₀ : slope r (plug L z)-slope r (plug L z') = (plug L u).Q-(plug L t).Q := by
      by_cases h : span L=0
      · rw [(zero_iff L).mp h];exact he
      have he₀ := ih (fun t ht => hu t (by simp [ht])) (hnear.mono (by omega))
        (by omega) (Nat.pos_of_ne_zero h)
      have hw := (same_prefix L hv hl).mpr hnear
      rw [hw _ (by omega),sub_self,zero_add] at he₀
      exact he₀
    have hh := link_difference (u:=v) (z:=plug L z) (v:=plug L z') (s:=plug L u)
      (t:=plug L t) hp (by rw [order_plug];omega) (hu v (by simp))
      (by rw [order_plug,order_plug];omega) (by rw [order_plug,order_plug,hv])
      (by rw [order_plug,order_plug,ht]) h₀
    rw [order_plug,← add_assoc] at hh
    exact hh

end StanleyM3.Cross
