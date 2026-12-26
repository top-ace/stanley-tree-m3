module
public import StanleyM3.Three.Frame

/-! Constant terms of earlier marks and of marks inside the descendant. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset

theorem mark_bit (hx : 2*i < x.order) :
    (markAt x i).coeff 0 = HFT.High.barR (scalar (bit x i)) := by
  rw [markAt,geom_coeff]
  exact congrArg _ (slope_at_zero (x := x) rfl hx)

theorem mark_bit_actual (hx : 2*i < x.order) (hp : Present x i) :
    (markAt x i).coeff 0 = 1 := by rw [mark_bit hx,bit,ite_eq_left hp,scalar,map_one,map_one]

theorem mark_bit_choice (hx : 2*i < x.order) :
    (markAt x i).coeff 0 = 0 ∨ (markAt x i).coeff 0 = 1 := by
  rw [mark_bit hx,bit,scalar]
  split <;> simp

namespace Frame
variable (H : Frame P e r z)
include H

theorem local_bit (hx : x ∈ l+h) (hi : i ≤ e) :
    (deriv (a-(P.b+i)) x).coeff 0 = (markAt (Path.lower x P.b) i).coeff 0 := by
  have := H.room.outer
  have := P.geo_lt
  have hv := (P.transfer_geom hx (e := i) (by omega)).coeff (show 0<P.d+i by omega)
  rw [Record.B,markAt,E_eq (q.maximal _ hx),Record.L,coeff_zero_eq_eval_zero (pathProd _ _ * _),eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,path_zero,one_mul] at hv
  exact hv

theorem old_read (hx : x ∈ l+h) :
    read z (root (Icc r a) x) = -1 := by
  rw [read_root (fun _ => H.band.above) H.band.prev (q.maximal _ hx) H.prev_lt,H.prev hx,Record.slope,
    mark_bit_actual (by rw [q.maximal _ hx]; exact P.half) (P.present hx)]

theorem new_read (hx : x ∈ l+h) :
    read r (root (Icc r a) x) = -1 := by
  rw [read_root (fun _ => H.band.above) H.band.mem (q.maximal _ hx) H.new_lt,H.newSize,
    H.local_bit hx le_rfl,mark_bit_actual (by rw [P.lower_order hx];exact H.next.inner)
      (H.next.actual (by have := H.room.outer; omega) hx)]

theorem root_choices (hx : x ∈ l+h) (hr : r ≤ i) (hi : i < a) :
    read i (root (Icc r a) x) = 0 ∨ read i (root (Icc r a) x) = -1 := by
  rw [read_root (fun _ => H.band.above) (mem_Icc.mpr ⟨hr,hi.le⟩) (q.maximal _ hx) hi,neg_eq_zero,
    neg_inj]
  have := H.oldSize
  have := H.newSize
  rcases le_or_gt z i with hv|hv
  · have hh := mark_bit_choice (x := x) (i := a-i) (by rw [q.maximal _ hx];have := P.half;omega)
    rwa [markAt,E_eq (q.maximal _ hx),Nat.sub_sub_self hi.le] at hh
  rw [show i = a-(P.b+(a-i-P.b)) by omega,H.local_bit hx (by omega)]
  apply mark_bit_choice
  rw [P.lower_order hx]
  have := H.next.inner
  omega

theorem gap_zero (hx : x ∈ l+h) (hi : z < i) (hi' : i < z+P.d) :
    read i (root (Icc r a) x) = 0 := by
  have := H.oldSize
  have := P.half
  have := P.size
  have hv : ¬ Present x (a-i) := (P.cut _ hx).2.2.2 _ (by omega) (by omega)
  have hh := mark_bit (x := x) (i := a-i) (by rw [q.maximal _ hx];omega)
  rw [markAt,E_eq (q.maximal _ hx),Nat.sub_sub_self (show i ≤ a by omega),bit,ite_eq_right hv,
    scalar,map_zero MvPolynomial.C,map_zero HFT.High.barR] at hh
  rw [read_root (fun _ => H.band.above) (mem_Icc.mpr ⟨H.band.ordered.le.trans hi.le,by omega⟩)
    (q.maximal _ hx) (by omega),neg_eq_zero]
  exact hh

end Frame

end StanleyM3.Three

