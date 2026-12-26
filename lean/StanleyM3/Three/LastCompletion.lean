module
public import StanleyM3.Three.QuadraticRoom

/-! Completing by an absent earlier mark. The remaining coefficient
counts the minimal contacts, less at most one from the root itself. -/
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

omit H in
theorem off_lower (V : OffCase q r z (Icc r a) x w G N δ)
    (hz : clearMarks (N 0) = 0) : 2*a+s < 3*r+z+w := by
  have hh := (q.original (V.hit V.prev V.ordered.ne' hz
    ((V.second hz).2.trans_ne (neg_ne_zero.mpr V.ne)))).1
  omega

theorem off_bound (V : OffCase q r z (Icc r a) x w G N δ) (L : OffProduct a r z σ G)
    (hz : clearMarks (N 0) = 0) : 3*a+s+1 < 3*r+2*z+w := by
  by_contra! he
  have := off_lower V hz
  let i := 3*a+s+1-(3*r+z+w)
  have hi : z ≤ i := by unfold i;omega
  have hi' : i ≤ a := by unfold i;omega
  have hr := V.ordered.le.trans hi
  exact V.complement hz hi (mem_Icc.mpr ⟨hr,hi'⟩) (L.old _ hi hi')
    (H.root_choices (x := x) (by simp [V.left]) hr) (by unfold i;omega)

theorem extra_nonzero (V : OffCase q r z (Icc r a) x w G N δ) (L : OffProduct a r z σ G)
    (hz : clearMarks (N 0) = 0) (hi : r ≤ i) (hi' : i < a) (ha : a = r+i+σ)
    (hv : 2*a < 3*r+i+w) : read i (restored a (Icc r a) u N) ≠ 0 := by
  have hh : read i (N 1) = 0 := by
    by_contra he
    rcases hi.eq_or_lt with h|h
    · subst i;have := V.upper_next he;omega
    have := V.upper (mem_Icc.mpr ⟨hi,hi'.le⟩) h.ne' he
    omega
  rw [V.full_first hz,ite_eq_right hi'.ne,mul_zero,add_zero]
  intro he
  have ht := V.cubic_next rfl i
  rw [he,hh,sub_zero,zero_add,(V.second hz).1] at ht
  have hu := L.edge i hi hi'.le ha
  rw [V.base] at hu
  rcases hu with hu|hu <;>
    rcases H.root_choices (x := x) (by simp [V.left]) hi hi' with hr|hr <;> rw [hr,hu] at ht
  · exact mul_ne_zero (by norm_num : (2:ℚ[X]) ≠ 0) V.ne (by linear_combination -ht)
  · exact V.ne (by linear_combination -ht)
  · exact mul_ne_zero (by norm_num : (3:ℚ[X]) ≠ 0) V.ne (by linear_combination -ht)
  exact mul_ne_zero (by norm_num : (2:ℚ[X]) ≠ 0) V.ne (by linear_combination -ht)

theorem extra_forbidden (V : OffCase q r z (Icc r a) x w G N δ) (L : OffProduct a r z σ G)
    (hz : clearMarks (N 0) = 0) (hi : r ≤ i) (hi' : i < a) (ha : a = r+i+σ)
    (hj : z < j) (hj' : j < z+P.d) (he : 3*a+s+1=3*r+j+i+w) : False := by
  have := P.size
  have := H.oldSize
  have := P.half
  have ha' : j < a := by omega
  have hv := H.extra_nonzero V L hz hi hi' ha (by omega)
  have hh := (V.packet H.top).two
    (mem_Icc.mpr ⟨V.ordered.le.trans hj.le,ha'.le⟩) (V.ordered.trans hj).ne'
    (mem_Icc.mpr ⟨hi,hi'.le⟩) he
  rw [V.old_vanish hz hj.le ha' (L.old _ hj.le ha'.le)
    (H.gap_zero (by simp [V.left]) hj hj'),zero_add] at hh
  exact hv hh

end Frame

end StanleyM3.Three

