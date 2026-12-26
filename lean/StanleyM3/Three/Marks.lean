module
public import StanleyM3.Three.Bits

/-! The intermediate slopes are products of the preceding path with
a common local slope. Their possible leading jumps are binary. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
namespace Frame
variable (H : Frame P e r z)
include H

theorem before_old (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : z < i) (hi' : i ≤ a) :
    Close P.d (deriv i y) (deriv i x) := by
  have := H.oldSize
  have hv := Record.earlier_mark H.trail hy hx (j := a-i) (by omega)
  rw [markAt,markAt,E_eq (q.maximal _ hy),E_eq (q.maximal _ hx),Nat.sub_sub_self hi'] at hv
  exact hv

theorem inside_eq (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i < e) :
    markAt (Path.lower x P.b) i = markAt (Path.lower y P.b) i := by
  have := H.next.inner
  have he := hi.trans_le H.next.bounded
  have hv := P.corrected_common H.trail (H.next.earlier i hi) he.le (by omega) _ hx _ hy
  simpa only [Record.corrected,Record.defect,ite_eq_right he.ne,add_zero] using hv

theorem middle (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : r < i) (hi' : i ≤ z) :
    Close P.d (deriv i y - deriv i x)
      ((P.L y-P.L x) * markAt (Path.lower x P.b) (a-i-P.b)) := by
  have := H.oldSize
  have := H.newSize
  have := H.room.outer
  have hs : a-(P.b+(a-i-P.b)) = i := by omega
  have hv := (P.transfer_geom hy (e := a-i-P.b) (by omega)).sub
    (P.transfer_geom hx (e := a-i-P.b) (by omega))
  rw [H.inside_eq hy hx (by omega),← sub_mul,Record.B,Record.B,markAt,markAt,
    E_eq (q.maximal _ hy),E_eq (q.maximal _ hx),hs] at hv
  exact hv.mono (Nat.le_add_right ..)

theorem middle_old (ht : Touch P x y n) (hi : r < i) (hi' : i ≤ a) :
    Close n (deriv i y) (deriv i x) := by
  have := ht.high
  rcases le_or_gt i z with hv|hv
  · exact ((H.middle ht.left ht.right hi hv).mono (by omega)).dvd
      (dvd_mul_of_dvd_left (ht.L_close H.trail) _)
  exact (H.before_old ht.left ht.right hv hi').mono (by omega)

theorem middle_head (ht : Touch P x y n) (hi : r < i) (hi' : i ≤ a) :
    (deriv i y-deriv i x).coeff n =
      (P.slope y-P.slope x).coeff n * (deriv i x).coeff 0 ∨
      (deriv i y-deriv i x).coeff n = 0 := by
  have := ht.high
  rcases le_or_gt i z with hv|hv
  · left
    rw [(H.middle ht.left ht.right hi hv).coeff (by omega),edge _ _ (ht.L_close H.trail),
      ht.L_head H.trail]
    have := H.newSize
    have := H.oldSize
    have := H.room.outer
    have he := H.local_bit ht.left (i := a-i-P.b) (by omega)
    rw [show a-(P.b+(a-i-P.b)) = i by omega] at he
    rw [he]
  right
  exact X_pow_dvd_iff.mp (H.before_old ht.left ht.right hv hi') _ (by omega)

theorem middle_all (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : r < i) (hi' : i ≤ a) :
    Close e (deriv i y) (deriv i x) := by
  have := H.next.bounded
  have := P.geo_lt
  rcases le_or_gt i z with hv|hv
  · exact ((H.middle hx hy hi hv).mono (by omega)).dvd
      (dvd_mul_of_dvd_left ((P.current H.trail.prior hy hx).product.mono H.next.bounded) _)
  exact (H.before_old hx hy hv hi').mono (by omega)

end Frame

end StanleyM3.Three

