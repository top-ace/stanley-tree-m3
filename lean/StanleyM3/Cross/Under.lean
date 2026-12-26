module
public import StanleyM3.Cross.Resection

/-! A position reachable from the current record, allowing the target
to lie beyond half the original order. It remains on the distinguished
chain inside the current descendant. -/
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
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

structure Reach (a m s c k w H J d e δ : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin m → RTree) (P : Fin m → List RTree) : Prop
    extends Record a m s c k w H J d e l h u v x y W P where
  distance : 0 < δ
  short : δ ≤ e
  limit : ∀ i,J+δ ≤ orders x y i

theorem Mismatch.reaches (p₀ : Mismatch a m s c k w H J d e δ l h u v x y W P) :
    Reach a m s c k w H J d e δ l h u v x y W P :=
  ⟨p₀.toRecord,p₀.distance,p₀.short,p₀.limit⟩

theorem count_ancestor {R : List RTree} (hs : ∀ t ∈ R,t.order ≤ r) (hz : r < z.order) :
    number (plug R z) r = number z r := by
  induction R with
  | nil => rfl
  | cons t R ih =>
    have hh : (plug R z).order ≠ r := by rw [order_plug];omega
    rw [plug,link,number_cons,count_below,ite_eq_right (Ne.symm hh),add_zero,node_children,
      number_eq_zero (hs t (by simp)),add_zero,ih (fun u hu => hs u (by simp [hu]))]

theorem Record.side_bound (q : Record a m s c k w H J d e l h u v x y W P)
    (hz : z ∈ l+h) : ∀ t ∈ route z J,t.order ≤ k := by
  have h₀ (i) (t) (ht : t ∈ P i ++ [W i]) : t.order ≤ k := by
    rcases List.mem_append.mp ht with h|h
    · exact q.side _ _ h
    rw [List.mem_singleton.mp h,q.size];exact q.width
  rcases Multiset.mem_add.mp hz with hz|hz
  · obtain ⟨i,rfl⟩ := q.paired.cover_left hz
    rw [q.route_J];exact h₀ _
  obtain ⟨i,rfl⟩ := q.paired.cover_right hz
  rw [q.right_route];exact h₀ _

variable (p₀ : Reach a m s c k w H J d e δ l h u v x y W P)
include p₀

theorem Reach.beyond : J < a-J-δ := by
  let i : Fin m := ⟨0,by have := p₀.three;omega⟩
  have := p₀.diag_short i
  have := p₀.limit i
  omega

theorem Reach.short_J : δ < J :=
  p₀.short.trans_lt (p₀.height.trans_le (p₀.width.trans p₀.endpoint))

theorem Reach.lower_half : 2*δ < a-J := by
  have := p₀.beyond;have := p₀.short_J;omega

theorem Reach.half_next (hm : 4 ≤ m) : 2*(J+δ)<a := by
  have ha := p₀.aw
  have hw := p₀.room_J
  have hv := Nat.mul_le_mul_right (J+(H-e)) (show 3 ≤ m-1 by omega)
  have he := p₀.short.trans_lt p₀.height
  have hd := p₀.width
  have hJ := p₀.endpoint
  omega

theorem Reach.present_iff (hz : z ∈ l+h) :
    Present (lower z J) δ ↔ 0 < number z (a-J-δ) := by
  have hv := p₀.beyond
  have hk := p₀.endpoint
  have hh := p₀.distance
  have hc := count_ancestor (z:=lower z J) (R:=route z J) (r:=a-J-δ)
    (fun t ht => (p₀.side_bound hz t ht).trans (by omega))
    (by rw [p₀.below_order hz];omega)
  rw [(p₀.present_J _ hz).spec.2] at hc
  rw [Path.present_iff hh,p₀.below_order hz,hc]

theorem Reach.present_same (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Present (lower z J) δ ↔ Present (lower z' J) δ := by
  rw [p₀.present_iff hz,p₀.present_iff hz']
  have hb := p₀.beyond
  have hδ := p₀.distance
  rw [show number z (a-J-δ) = number z' (a-J-δ) from
    p₀.table _ (by omega) (by omega) _ hz _ hz']

theorem Reach.smaller_reach (hj : 0 < j) (hd : j ≤ δ) :
    Reach a m s c k w H J d e j l h u v x y W P :=
  ⟨p₀.toRecord,hj,hd.trans p₀.short,fun i => (Nat.add_le_add_left hd _).trans (p₀.limit i)⟩

end StanleyM3.Cross
