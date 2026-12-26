module
public import StanleyM3.Three.OffCase

/-! The corresponding completion tests at the lowest zv² term when
the new cut matches. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

variable {δ : ℚ[X]}

structure OnCase (q : Alpha a 3 s c k l h u v) (r z : ℕ) (S : Finset ℕ)
    (x : RTree) (w : ℕ) (G : R) (N : ℕ → R) (δ : ℚ[X]) : Prop
    extends Stripped q r z S x w 2 G N where
  all : a ∈ S
  z_lt : z < a
  origin : read z (root S x) = -1
  empty : clearMarks G = 0
  first : read z G = δ
  second : read2 z z G = 0
  ne : δ ≠ 0

namespace OnCase
variable (P : OnCase q r z S x w G N δ)
include P

theorem old_absent (hi : i ∈ S) (hi' : i ≠ r) (hg : read i G = 0) :
    read i (restored a S u N) = 0 := by
  have he := P.one_equation hi P.empty
  rw [hg,sub_eq_zero] at he
  have hh : read i (N 0) = 0 :=
    (P.single_split hi hi' P.empty).elim id (fun h => he.trans h)
  rw [P.full_first (P.zeroth P.empty _),hh,P.zeroth P.empty _,zero_mul,zero_add]

theorem lone_forbidden (hi : i ∈ S) (hi' : i ≠ r) (hg : read i G = 0)
    (he : 3*a+s+1 = 2*r+z+i+w) : read z (N 0) = 0 := by
  have hh := (P.packet P.all).two P.prev P.ordered.ne' hi he
  rwa [P.old_absent hi hi' hg,add_zero,P.full_first (P.zeroth P.empty _),
    P.zeroth P.empty _,zero_mul,add_zero] at hh

theorem lone_limit (hz : read z (N 0) ≠ 0) : 2*a+s < 2*r+z+w := by
  have hh := (q.original (P.hit P.prev P.ordered.ne' (P.zeroth P.empty 0) hz)).1
  omega

theorem shifted (hz : read z (N 0) = 0) :
    read z (N 1) = -δ ∧ read2 z z (N 0) = -2*δ := by
  rcases P.two_places P.empty P.origin P.first P.second with h|h
  · exact (P.ne (h.1.symm.trans hz)).elim
  exact h.2

theorem shifted_limit (hz : read z (N 0) = 0) :
    2*a+s < 2*r+2*z+w ∧ 2*r+z+w ≤ 2*a := by
  have hh := P.shifted hz
  have he := P.upper P.prev P.ordered.ne' (j := 1) (hh.1.trans_ne (neg_ne_zero.mpr P.ne))
  exact ⟨P.lower_two (P.zeroth P.empty _) hz (hh.2.trans_ne
    (mul_ne_zero (by norm_num) P.ne)),by omega⟩

theorem restored_zz (hs : s < z) (hz : read z (N 0) = 0) :
    read2 z z (restored a S u N) = -2*δ := by
  rw [P.full_second P.z_lt P.prev hs hs (P.zeroth P.empty _),ite_eq_right P.z_lt.ne,
    mul_zero,add_zero,(P.shifted hz).2]


theorem forbidden (hs : s < z) (hz : read z (N 0) = 0)
    (hi : i ∈ S) (hi' : i ≠ r) (hs' : s < i)
    (hg : read i G = 0 ∨ read i G = δ) (hg' : read2 z i G = 0)
    (hr : i < a → read i (root S x) = 0 ∨ read i (root S x) = -1)
    (he : 3*a+s+1 = 2*r+2*z+i+w) : False := by
  have hh := (P.packet P.all).three P.prev P.ordered.ne' hi hi' he
  rw [P.restored_zz hs hz,P.full_second P.z_lt hi hs' hs (P.zeroth P.empty _),
    (P.shifted hz).1] at hh
  rcases (P.bounded i hi).2.eq_or_lt with e|e
  · subst i
    rw [read2,P.absent P.all,read,map_zero,map_zero,ite_eq_left rfl] at hh
    exact mul_ne_zero (by norm_num : (-4:ℚ[X]) ≠ 0) P.ne (by linear_combination hh)
  rw [ite_eq_right e.ne,mul_zero,add_zero] at hh
  have ht := (P.two_equation hi P.empty P.origin).trans hg'
  rw [(P.shifted hz).1] at ht
  have hv : read i (N 1) = 0 ∨ read i (N 1) = -δ := by
    rcases P.single_split hi hi' P.empty with h|h
    · have hj := P.one_equation hi P.empty
      rw [h,zero_sub] at hj
      rcases hg with h|h
      · exact .inl (neg_eq_zero.mp (hj.trans h))
      exact .inr (by linear_combination -hj - h)
    exact .inl h
  rcases hv with h|h <;> rcases hr e with h'|h' <;> rw [h,h'] at ht
  · exact mul_ne_zero (by norm_num : (-2:ℚ[X]) ≠ 0) P.ne (by linear_combination hh - 2*ht)
  · exact mul_ne_zero (by norm_num : (-4:ℚ[X]) ≠ 0) P.ne (by linear_combination hh - 2*ht)
  · exact mul_ne_zero (by norm_num : (-4:ℚ[X]) ≠ 0) P.ne (by linear_combination hh - 2*ht)
  exact mul_ne_zero (by norm_num : (-6:ℚ[X]) ≠ 0) P.ne (by linear_combination hh - 2*ht)

end OnCase
end StanleyM3.Three

