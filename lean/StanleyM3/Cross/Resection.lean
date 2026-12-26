module
public import StanleyM3.Cross.Record

/-! Exact paths, sizes and contacts at a recorded position. -/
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

include q

theorem Record.right_route (i : Fin m) : route (y i) J=P i++[W i] := by
  rw [← (q.same_J i).route_eq le_rfl (q.half_J.le.trans_eq (q.left_order i).symm),q.route_J]

theorem Record.left_plug (i : Fin m) : x i = plug (P i) (link (W i) (lower (x i) J)) := by
  have hh := (q.present_J _ (q.left_mem i)).spec.2
  rw [q.route_J,plug_append] at hh
  exact hh.symm

theorem Record.right_plug (i : Fin m) : y i = plug (P i) (link (W i) (lower (y i) J)) := by
  have hh := (q.present_J _ (q.right_mem i)).spec.2
  rw [q.right_route,plug_append] at hh
  exact hh.symm

theorem Record.below_order (hz : z ∈ l+h) : (lower z J).order=a-J :=
  sub_order (q.present_J z hz) (q.maximal z hz)

theorem Record.left_below (i : Fin m) : (lower (x i) J).order=a-J :=
  q.below_order (q.left_mem i)

theorem Record.right_below (i : Fin m) : (lower (y i) J).order=a-J :=
  q.below_order (q.right_mem i)

theorem Record.left_trunk (i : Fin m) : product (x i) J=off (P i)*(W i).P := by
  rw [product,q.route_J,off_append,off,off,mul_one]

theorem Record.right_trunk (i : Fin m) : product (y i) J=off (P i)*(W i).P := by
  rw [product,q.right_route,off_append,off,off,mul_one]

theorem Record.contact_lt_d (h : i ≠ t) : heights k x i t-(H-e)<d := by
  have hh := q.contacts i t h
  have hv := rho_lt (q.size t) (q.size i) (q.inj.ne h.symm)
  unfold M3.rho at hv
  rwa [hh.first_eq] at hv

theorem Record.drop_bounds (h : i ≠ t) :
    e ≤ heights k x i t-(H-e) ∧ heights k x i t-(H-e)<d := by
  have hh := (q.between h).1
  have := q.reduced
  exact ⟨by omega,q.contact_lt_d h⟩

theorem Record.slope_pair (i : Fin m) : slope (a-J) (x i)=slope (a-J) (y i) := by
  have he := slope_agree (q.same_J i) (q.half_J.trans_eq (q.left_order i).symm)
    (q.diagonal_low i)
  rw [E_eq (q.left_order i),E_eq (q.right_order i)] at he
  exact he.eq_of_bound ((slope_bound (q.left_order i) _).trans_lt
    (by have := q.high_diag i;omega)) ((slope_bound (q.right_order i) _).trans_lt
      (by have := q.high_diag i;omega))

theorem Record.diag_short (i : Fin m) : orders x y i < a-J := by
  by_contra! h
  have hp := (q.present_J _ (q.left_mem i)).spec.2
  have hp' := (q.present_J _ (q.right_mem i)).spec.2
  rw [q.right_route,← q.route_J] at hp'
  have he : lower (x i) J=lower (y i) J := by
    apply restore_segment (route (x i) J) ((q.left_below i).trans (q.right_below i).symm)
    rw [hp,hp',q.left_below]
    exact (q.diagonal_low i).mono h
  rw [he,hp'] at hp
  exact q.separate (q.paired.mem_left i) (q.paired.mem_right i) hp.symm

theorem Record.below_pair (i : Fin m) :
    Agree (orders x y i) (lower (x i) J).P (lower (y i) J).P := by
  have h₁ := (q.present_J _ (q.left_mem i)).spec.2
  have h₂ := (q.present_J _ (q.right_mem i)).spec.2
  rw [q.right_route,← q.route_J] at h₂
  apply (same_prefix (route (x i) J) ((q.left_below i).trans (q.right_below i).symm)
    ((q.diag_short i).le.trans_eq (q.left_below i).symm)).mp
  rw [h₁,h₂];exact q.diagonal_low i

theorem Record.trunk_start (h : i ≠ t) :
    Starts (heights k x i t-(H-e)) (product (x i) J-product (x t) J) := by
  have he := (q.contacts i t h).mul (off_start (P i))
  rw [Nat.add_zero] at he
  apply he.congr
  rw [sub_mul,mul_comm (W i).P,mul_comm (W t).P,q.left_trunk,q.left_trunk]
  exact (Agree.refl _ _).sub (((q.earlier i t).mono (q.contact_lt_d h)).mul (Agree.refl _ _))

theorem Record.prefixQ (hz : z ∈ l+h) :
    Agree (a-J+d) z.Q (product z J*(lower z J).Q) := by
  have he (i : Fin m) (h : z=plug (P i) (link (W i) (lower z J)))
      (h' : product z J=off (P i)*(W i).P) : Agree (a-J+d) z.Q (product z J*(lower z J).Q) := by
    have ht := truncate_path (P i) (link (W i) (lower z J))
    rw [order_link,q.size,q.below_order hz,add_comm d,← h,P_link,← mul_assoc,← h'] at ht
    exact ((truncate_Q z).mono (by rw [q.maximal z hz];have := q.endpoint;have := q.width;have := q.half_J;omega)).trans ht
  rcases Multiset.mem_add.mp hz with hx|hy
  · obtain ⟨i,rfl⟩ := q.paired.cover_left hx
    exact he i (q.left_plug i) (q.left_trunk i)
  obtain ⟨i,rfl⟩ := q.paired.cover_right hy
  exact he i (q.right_plug i) (q.right_trunk i)

theorem Record.transfer (hz : z ∈ l+h) (hj : J < a-J-j) :
    Agree (d+j) (slope (a-J-j) z) (product z J * E (lower z J) j) := by
  have hv := (q.prefixQ hz).pd (a-J-j)
  rw [pderiv_mul,Connected.pderiv_of_degree ((trunk_degree (q.present_J _ hz)).trans_lt hj),
    zero_mul,zero_add,← E_eq (q.below_order hz) j,show a-J+d-(a-J-j)=d+j by omega] at hv
  exact hv

theorem Record.first (hz : z ∈ l+h) :
    Agree d (slope (a-J) z) (product z J) := by
  have hh := q.transfer (j:=0) hz (by have := q.half_J;omega)
  rwa [Nat.add_zero,Nat.sub_zero,E_zero,mul_one] at hh

theorem Record.slope_contact (h : i ≠ t) :
    Starts (heights k x i t-(H-e)) (slope (a-J) (x i)-slope (a-J) (x t)) :=
  (q.trunk_start h).congr (((q.first (q.left_mem i)).symm.sub
    (q.first (q.left_mem t)).symm).mono (q.contact_lt_d h))

theorem Record.paid : Controlled a k (a-J) (H-e) x y := by
  refine ⟨by have := q.endpoint;have := q.half_J;omega,Nat.sub_le _ _,?_,?_⟩
  · intro i;rw [q.slope_pair];exact Agree.refl _ _
  intro i t h;exact agree_sub.mp (q.slope_contact h).1

end StanleyM3.Cross
