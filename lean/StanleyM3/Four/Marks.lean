module
public import StanleyM3.Four.Frame

/-! The two linear readings and the genuine quadratic in the new
mark. The auxiliary marks are larger than a−r. Hence they never
contribute mixed terms within a branch. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Four
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint StanleyM3.Three

variable {a s c k i j n d b r z t e w : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a 4 s c k l h u v} {P : Record q} {strong : Bool}
variable {A B F G : R} {N : ℕ → R}


theorem extra_bound (ha : 2*r ≤ a) (hi : i ∈ marks a r) (hj : i ≠ r) :
    r < i ∧ i ≤ a ∧ a < i+r := by
  have := mem_Icc.mp ((mem_insert.mp hi).resolve_left hj)
  omega

theorem include_mark (hr : r ≤ a) (hi : i ≤ a) (hj : a < i+r) : i ∈ marks a r := by
  exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega,hi⟩)

namespace Scene
variable (H : Scene P strong e r z)
include H

theorem old_read (hx : x ∈ l+h) :
    read z (root (marks a r) x) = -1 := by
  rw [read_root (fun _ => H.band.above) H.band.prev (q.maximal _ hx) H.prev_lt,H.prev hx,Record.slope,
    mark_bit_actual (by rw [q.maximal _ hx]; exact P.half) (P.present hx)]


theorem root_choices (hx : x ∈ l+h) (hi : i ∈ marks a r) (hj : i ≠ r) (hi' : i < a) :
    read i (root (marks a r) x) = 0 ∨ read i (root (marks a r) x) = -1 := by
  have := extra_bound H.repeated hi hj
  have hh := mark_bit_choice (x := x) (i := a-i) (by rw [q.maximal _ hx];omega)
  rw [read_root (fun _ => H.band.above) hi (q.maximal _ hx) hi',neg_eq_zero,neg_inj]
  rwa [markAt,E_eq (q.maximal _ hx),Nat.sub_sub_self hi'.le] at hh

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
    have he := (P.transfer_geom ht.left (e := a-i-P.b) (by omega)).coeff
      (show 0<P.d+(a-i-P.b) by have := P.positive; have := P.geo_le; omega)
    rw [Record.B,markAt,E_eq (q.maximal _ ht.left),
      show a-(P.b+(a-i-P.b)) = i by omega,Record.L,
      coeff_zero_eq_eval_zero (pathProd _ _ * _),eval_mul,← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero,path_zero,one_mul] at he
    rw [← he]
    rfl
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


/-- The only mixed derivative that has to be compared rather than
set to zero is the repeated derivative at r. -/
theorem free_close (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : n ≤ k)
    (hl : ∀ i ∈ marks a r, Close n (deriv i y) (deriv i x))
    (hq : Close n (P.quad e y) (P.quad e x)) :
    X^n ∣ free (marks a r) (y.Q-x.Q) := by
  apply free_order
  · rw [map_sub]
    exact geom_close ((q.failure.prefix.qagree q.toPair (by have := q.half;omega) hy hx).mono hn)
  · intro i hi
    rw [map_sub,map_sub]
    exact hl i hi
  · intro i hi j hj
    rw [map_sub,map_sub,map_sub]
    by_cases hm : i=r ∧ j=r
    · rw [hm.1,hm.2,H.newSize]
      exact hq
    have := H.band.bounded _ hi
    have := H.band.bounded _ hj
    have ha : a < i+j := by
      by_cases hv : i=r
      · have := extra_bound H.repeated hj (by tauto)
        omega
      have := extra_bound H.repeated hi hv
      omega
    rw [quadratic_zero (q.maximal _ hy) ha (H.band.bounded _ hi).2,
      quadratic_zero (q.maximal _ hx) ha (H.band.bounded _ hi).2,sub_self]
    exact dvd_zero _
  intro i hi j hj b hb
  have := (H.band.bounded _ hi).1
  have := (H.band.bounded _ hj).1
  have := (H.band.bounded _ hb).1
  have := H.band.triple
  have := H.band.big
  rw [map_sub,map_sub,map_sub,cubic_zero (q.maximal _ hy) (by omega) (by omega),
    cubic_zero (q.maximal _ hx) (by omega) (by omega),sub_zero]

theorem erase_close (hx : x ∈ l+h) (hy : y ∈ l+h) :
    X^e ∣ free ((marks a r).erase r) (y.Q-x.Q) := by
  have hn := (H.next.bounded.trans_lt H.trail.geo_lt).le
  apply free_order
  · rw [map_sub]
    exact geom_close ((q.failure.prefix.qagree q.toPair (by have := q.half;omega) hy hx).mono hn)
  · intro i hi
    obtain ⟨hu,hv⟩ := mem_erase.mp hi
    have he := extra_bound H.repeated hv hu
    rw [map_sub,map_sub]
    exact H.middle_all hx hy he.1 he.2.1
  · intro i hi j hj
    obtain ⟨hu,hv⟩ := mem_erase.mp hi
    obtain ⟨hu',hv'⟩ := mem_erase.mp hj
    have he := extra_bound H.repeated hv hu
    have := extra_bound H.repeated hv' hu'
    rw [map_sub,map_sub,map_sub,quadratic_zero (q.maximal _ hy) (by omega) he.2.1,
      quadratic_zero (q.maximal _ hx) (by omega) he.2.1,sub_self]
    exact dvd_zero _
  intro i hi j hj b hb
  have := (H.band.bounded _ (mem_erase.mp hi).2).1
  have := (H.band.bounded _ (mem_erase.mp hj).2).1
  have := (H.band.bounded _ (mem_erase.mp hb).2).1
  have := H.band.triple
  have := H.band.big
  rw [map_sub,map_sub,map_sub,cubic_zero (q.maximal _ hy) (by omega) (by omega),
    cubic_zero (q.maximal _ hx) (by omega) (by omega),sub_zero]

end Scene

end StanleyM3.Four
