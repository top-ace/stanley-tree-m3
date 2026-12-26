module
public import StanleyM3.Three.ThirdTest

/-! Algebraic tests at the lowest v³ term of a disjoint new cut. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

variable {δ : ℚ[X]}

structure OffCase (q : Alpha a 3 s c k l h u v) (r z : ℕ) (S : Finset ℕ)
    (x : RTree) (w : ℕ) (G : R) (N : ℕ → R) (δ : ℚ[X]) : Prop
    extends Stripped q r z S x w 3 G N where
  all : a ∈ S
  z_lt : z < a
  origin : read z (root S x) = -1
  base : clearMarks G = δ
  no_z : read z G = 0
  ne : δ ≠ 0

namespace OffCase
variable (P : OffCase q r z S x w G N δ)
include P

theorem no_base (hh : ∀ i, z < i → i ≤ a → 3*a+s+1=3*r+i+w → i ∈ S)
    (hb : 3*r+w < 2*a+s+1+(a-z)) : clearMarks (N 0) = 0 := by
  by_contra hz
  have ha := (P.base_bounds hz).1
  have he : 3*a+s+1 = 3*r+(3*a+s+1-(3*r+w))+w := by
    have := P.z_lt
    omega
  let i := 3*a+s+1-(3*r+w)
  have hi : z < i := by unfold i;omega
  have ht := (P.packet P.all).one (hh i hi (by unfold i;omega) he)
    (P.ordered.trans hi).ne' he
  rw [P.full_const] at ht
  exact hz ht

theorem second (hz : clearMarks (N 0) = 0) :
    clearMarks (N 1) = -δ ∧ read z (N 0) = -δ := by
  rcases P.three_places rfl P.origin P.base P.no_z with h|h
  · exact (P.ne (h.1.symm.trans hz)).elim
  exact h.2

theorem restored_z (hz : clearMarks (N 0) = 0) :
    read z (restored a S u N) = -δ := by
  rw [P.full_first hz,ite_eq_right P.z_lt.ne,mul_zero,add_zero,(P.second hz).2]

theorem old_vanish (hz : clearMarks (N 0) = 0) (hi : z ≤ i) (he : i < a)
    (hg : read i G = 0) (hr : read i (root S x) = 0) :
    read i (restored a S u N) = 0 := by
  have hp : charge r z i = 2 := by
    rw [charge,ite_eq_right (not_lt.mpr (P.ordered.le.trans hi)),ite_eq_right (not_lt.mpr hi)]
  have hh := P.cubic_next rfl i
  rw [hr,hg,mul_zero,add_zero,read_thin (P.bound 1) (by rw [hp];decide),sub_zero] at hh
  rw [P.full_first hz,hh,ite_eq_right he.ne,mul_zero,add_zero]

theorem complement (hz : clearMarks (N 0) = 0)
    (hi : z ≤ i) (hu : i ∈ S) (hg : read i G = 0)
    (hr : i < a → read i (root S x) = 0 ∨ read i (root S x) = -1)
    (he : 3*a+s+1 = 3*r+z+i+w) : False := by
  have hh := (P.packet P.all).two P.prev P.ordered.ne' hu he
  rw [P.restored_z hz] at hh
  rcases (P.bounded i hu).2.eq_or_lt with e|e
  · subst i
    rw [P.full_first hz,read,P.absent P.all,map_zero,zero_add,ite_eq_left rfl,mul_one,
      (P.second hz).1] at hh
    exact mul_ne_zero (by norm_num : (-2:ℚ[X]) ≠ 0) P.ne (by linear_combination hh)
  rcases hr e with h|h
  · rw [P.old_vanish hz hi e hg h,add_zero] at hh
    exact P.ne (neg_eq_zero.mp hh)
  have hp : charge r z i = 2 := by
    rw [charge,ite_eq_right (not_lt.mpr (P.ordered.le.trans hi)),ite_eq_right (not_lt.mpr hi)]
  have ht := P.cubic_next rfl i
  rw [h,hg,read_thin (P.bound 1) (by rw [hp];decide),sub_zero,(P.second hz).1] at ht
  rw [P.full_first hz,ite_eq_right e.ne,mul_zero,add_zero] at hh
  exact mul_ne_zero (by norm_num : (2:ℚ[X]) ≠ 0) P.ne (by linear_combination ht - hh)

end OffCase
end StanleyM3.Three

