module
public import StanleyM3.Cross.RowAction

/-! A second mark whose cross contacts drop by at most e can lose
at most e units of free precision. The assertion does not require
this second mark to be linear on the original branches. -/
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

open Pairing (CostLow Op)
variable {e : ℕ} {z : RTree}

structure Controlled (a k r e : ℕ) (x y : Fin m → RTree) : Prop where
  low : k < r
  high : r ≤ a
  pairs : ∀ i, Agree (orders x y i) (slope r (x i)) (slope r (y i))
  bound : ∀ i j, i ≠ j →
    Agree (heights k x i j-e) (slope r (x i)) (slope r (x j))

theorem fixed_slope (ho : z.order=a) (hh : k < r) :
    pderiv a (slope r z)=0 ∧ pderiv (a-k) (slope r z)=0 := by
  have hz := (slope_bound ho r)
  have hp := ho ▸ z.order_pos
  have hl := Nat.sub_lt hp (show 0<r by omega)
  refine ⟨Connected.pderiv_of_degree (hz.trans_lt hl),?_⟩
  by_cases he : r ≤ a
  · exact Connected.pderiv_of_degree (hz.trans_lt (by omega))
  rw [slope,Connected.pderiv_of_degree ((bounds _).1.trans_lt (by omega)),map_zero]

theorem fixed_top (ho : z.order=a) (hh : 2*k < a) :
    pderiv a (slope (a-k) z)=0 ∧ pderiv (a-k) (slope (a-k) z)=0 :=
  fixed_slope ho (by omega)

theorem subst_low_cost {D : ℕ → ℕ} (hd : D a=0) (hh : CostLow D n F) (A : R) :
    CostLow D n (subst a A F) := by
  rw [CostLow,← cost_at_mark (cost D)]
  exact dvd_eval (fun i => by rw [coeff_map]; exact (cost_fit hd F).mp hh _) _

def relative (a r : ℕ) (z : RTree) : Op :=
  Pairing.part r - slope r z • Pairing.part a

theorem relative_row (ho : z.order=a) (r : ℕ) (t : RTree) :
    relative a r t z.Q = slope r z - slope r t := by
  rw [relative,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,Pairing.part_apply,
    Pairing.part_apply,top_deriv ho,mul_one];rfl

variable (q : Opening a m s c k w H l h u v x y) (hr : Controlled a k r e x y)
include q hr

theorem Controlled.cross (b i : Fin m) :
    Agree (w-e+rank k (x b) (y i)-w) (slope r (y i)) (slope r (x b)) := by
  rw [q.node_rank]
  by_cases he : i=b
  · subst i
    rw [ite_eq_left rfl]
    exact (hr.pairs b).symm.mono (by omega)
  rw [ite_eq_right he]
  have h₁ := (q.between (Ne.symm he)).2
  have h₂ := (q.order_bounds i).1
  by_cases hv : e ≤ w
  · exact ((hr.pairs i).symm.mono (by omega)).trans ((hr.bound b i (Ne.symm he)).symm.mono
      (by omega))
  have hk := q.roomy
  have hx := Nat.le_mul_of_pos_left k (show 0<m by have := q.three;omega)
  exact fun _ h => by omega

theorem Controlled.cost : CostLow (freePrice a k) (w-e) (pderiv r (core l h)) := by
  let b : Fin m := ⟨0,by have := q.three;omega⟩
  have hh := fixed_slope (q.left_order b) hr.low
  have ha : Action a (a-k) (relative a r (x b)) :=
    (Action.atom ..).sub ((Action.atom ..).mul hh.1 hh.2)
  have hv : CostLow (freePrice a k) (w-e) (subst a (-tailQ (x b)) (relative a r (x b) (core l h))) := by
    apply q.anchor ha
    · rw [relative_row (q.left_order b),sub_self]
    · intro i
      obtain ⟨h₁,h₂⟩ := fixed_slope (q.right_order i) hr.low
      rw [relative_row (q.right_order i),map_sub,map_sub,h₁,h₂,hh.1,hh.2,sub_zero]
      simp
    intro i
    rw [relative_row (q.right_order i),agree_sub];exact hr.cross q b i
  apply q.recover_band b _ (q.derivative_band hr.high)
  rw [relative,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,Pairing.part_apply,
    Pairing.part_apply,map_sub,map_mul] at hv
  have hh' := subst_low_cost (price_a a k) (zero_cost_pd (price_a a k) q.free_cost 1)
    (-tailQ (x b))
  change CostLow _ w (subst a (-tailQ (x b)) (pderiv a (core l h))) at hh'
  simpa only [sub_add_cancel] using hv.add ((hh'.mono (Nat.sub_le w e)).left
    (subst a (-tailQ (x b)) (slope r (x b))))

theorem Controlled.tilt : Tilt a k w (w-e) 0 l h (Pairing.part r) := by
  refine ⟨Action.atom ..,by omega,hr.cost q,fun _ _ => by simp [CostLow],?_⟩
  intro z hz
  rw [Pairing.part_apply,slope,MvPolynomial.pderiv_comm]
  exact (fixed_slope (q.maximal z hz) hr.low).2

theorem Controlled.jump_dual :
    Dual (w-e) (top a k x) (fun i => slope r (x i)-slope r (y i)) :=
  (hr.tilt q).variation q

theorem Controlled.mean_dual :
    Dual (w-e) (top a k x) (fun i => deltaQ x y i * (slope r (x i)+slope r (y i))) :=
  (hr.tilt q).mean_regular q

theorem Controlled.mean_contact (i t : Fin m) (hi : i ≠ t) :
    Agree (heights k x i t-e) (slope r (x i)+slope r (y i)) (slope r (x t)+slope r (y t)) := by
  have hb := (q.between hi).2
  have hi' := (q.order_bounds i).1
  have ht' := (q.order_bounds t).1
  exact (hr.bound i t hi).add (((hr.pairs i).symm.mono (by omega)).trans
    ((hr.bound i t hi).trans ((hr.pairs t).mono (by omega))))

end StanleyM3.Cross
