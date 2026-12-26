module
public import StanleyM3.Three.OffTerm

/-! The paired factor has a linear leading form. Its earlier
coefficients vanish, and the intermediate coefficients record the
actual positions of the descendant. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset

structure OnTerm (a r z : ℕ) (F : R) : Prop where
  constant : clearMarks F = 0
  ne : read z F ≠ 0
  past : ∀ i, z < i → i ≤ a → read i F = 0
  choices : ∀ i, r < i → i ≤ a → read i F = 0 ∨ read i F = read z F
  pair : ∀ i, r ≤ i → i ≤ a → read2 z i F = 0

namespace Frame
variable (H : Frame P e r z)
include H

theorem same_type (hx : x ∈ l+h) (hy : y ∈ l+h) (he : P.new e y = P.new e x) :
    P.corrected e y = P.corrected e x :=
  curve_inj ((H.next.label_iff H.trail H.room.outer hx hy).mpr he)

theorem on_mixed (hx : x ∈ l+h) (hy : y ∈ l+h) (he : P.new e y = P.new e x)
    (hi : i ∈ Icc r a) (hj : j ∈ Icc r a) :
    Disjoint.mix i j y = Disjoint.mix i j x := by
  have := H.room.second
  have := H.newSize
  have := mem_Icc.mp hi
  have := mem_Icc.mp hj
  apply H.mixed_equal hx hy hi hj le_rfl _ (by omega)
  rw [H.same_type hx hy he]
  exact Close.refl ..

theorem on_close (J : Touch P x y n) (he : P.new e y = P.new e x) :
    X^n ∣ free (Icc r a) (y.Q-x.Q) := by
  apply H.free_order_of_marks J.left J.right (J.bound H.trail).le (Subset.refl _)
  · intro i hi
    have hi := mem_Icc.mp hi
    rcases hi.1.eq_or_lt with rfl|h
    · rw [H.subsequent J.left,H.subsequent J.right]
      exact J.B_close H.trail H.room (H.same_type J.left J.right he)
    exact H.middle_old J h hi.2
  intro i hi j hj
  rw [H.on_mixed J.left J.right he hi hj]
  exact Close.refl ..

theorem on_term (J : Touch P x y n) (he : P.new e y = P.new e x) :
    ∃ F, OnTerm a r z F ∧ read z F = (P.slope y-P.slope x).coeff n ∧
      HighCol.At (entries (Icc r a) y-entries (Icc r a) x) n F := by
  let F := (free (Icc r a) (y.Q-x.Q)).coeff n
  have hi (i : ℕ) (h : r ≤ i) (h' : i ≤ a) : read i F = (deriv i y-deriv i x).coeff n := by
    rw [show F = _ from rfl,read_free (fun _ => H.band.above) (mem_Icc.mpr ⟨h,h'⟩),slice,
      map_sub,map_sub]
    rfl
  have hz : read z F = (P.slope y-P.slope x).coeff n := by
    rw [hi _ H.band.ordered.le H.prev_lt.le,H.prev J.left,H.prev J.right]
  rw [difference q J.left J.right]
  refine ⟨F,⟨?_,by rw [hz];exact J.hit,?_,?_,?_⟩,hz,H.on_close J he,rfl⟩
  · unfold F
    rw [clear_coeff (fun _ => H.band.above),map_sub]
    exact X_pow_dvd_iff.mp (geom_close
      (q.failure.prefix.qagree q.toPair (by have := q.half;omega) J.right J.left)) _ (J.bound H.trail)
  · intro i hv hv'
    rw [hi i (H.band.ordered.trans hv).le hv']
    exact X_pow_dvd_iff.mp (H.before_old J.left J.right hv hv') _ (by have := J.high;omega)
  · intro i hv hv'
    rw [hi i hv.le hv',hz]
    rcases H.middle_head J hv hv' with hh|hh
    · rw [hh]
      rcases hv'.eq_or_lt with rfl|hb
      · have hc := H.before_old J.left J.right H.prev_lt le_rfl
        left;rw [← hh]
        exact X_pow_dvd_iff.mp hc _ (by have := J.high;omega)
      have hu := H.root_choices J.left hv.le hb
      rw [read_root (fun _ => H.band.above) (mem_Icc.mpr ⟨hv.le,hv'⟩) (q.maximal _ J.left) hb,
        neg_eq_zero,neg_inj] at hu
      rcases hu with hu|hu <;> simp [hu]
    exact Or.inl hh
  intro i hv hv'
  unfold F
  rw [read2_free (fun _ => H.band.above) H.band.prev (mem_Icc.mpr ⟨hv,hv'⟩),slice,map_sub,
    map_sub,map_sub]
  change (Disjoint.mix i z y-Disjoint.mix i z x).coeff n = 0
  rw [H.on_mixed J.left J.right he (mem_Icc.mpr ⟨hv,hv'⟩) H.band.prev,sub_self,coeff_zero]

end Frame

end StanleyM3.Three

