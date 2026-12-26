module
public import StanleyM3.Four.Matched

/-! Disjoint new types give the v⁴ reading. If the x² term survives,
the z² term is forced and can be completed. If x survives, complete
xv⁴ or zv⁴ according to the original interval. The mixed test avoids
any need to diagonalize the quadratic column. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Four
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint StanleyM3.Three

variable {a s c k i j n d b r z t e w : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a 4 s c k l h u v} {P : Record q} {strong : Bool}
variable {A B F G : R} {N : ℕ → R}

namespace Panel
variable (D : Panel P strong e r z x w t G N)
include D

theorem square_test (ht : t = 4) (hg : Off a r G) (hb : clearMarks (N 2) ≠ 0) : False := by
  subst t
  have := D.limits
  have := D.later
  have := D.newSize
  have := D.oldSize
  have := D.repeated
  have := D.room.outer
  have hu := (q.original (D.hit hb)).2
  have h₁ : clearMarks (N 1) = 0 := by
    by_contra hn
    exact (by decide : (1:ℕ) ≠ 2) (q.unique_column (D.hit hn) (D.hit hb))
  have hr (i) (hi : i ∈ marks a r) (hj : i ≠ r) :
      read i (N 1) = -2*clearMarks (N 2)*read i (root (marks a r) x) := by
    have ha := D.band.bounded i hi
    have h₀ : read i (N 0) = 0 := by
      by_contra hn
      have := (q.original (D.hit_one hi hj hn)).1
      omega
    have hh := D.one_eq hi hj
    rw [h₀,h₁,hg.vanish hi hj] at hh
    linear_combination -hh
  have hz := hr z D.band.prev D.band.ordered.ne'
  rw [D.old_root,neg_mul,neg_mul_neg,mul_one] at hz
  have hh (i) (hi : i ∈ marks a r) (hj : i ≠ r) :
      read2 z i (N 0) = read i (N 1) := by
    have he := D.two_eq hi hj
    rw [hz,sub_self,zero_mul,add_zero,hg.pair hi hj,sub_eq_zero] at he
    exact he
  refine D.double_test (hz.trans_ne (mul_ne_zero two_ne_zero hb))
    (.inl (hh z D.band.prev D.band.ordered.ne')) (by omega) ?_
  intro i hi hj ha
  rw [hh i hi hj,hr i hi hj]
  rcases D.root_choices (x := x) (by simp [D.left]) hi hj ha with h|h
  · left;rw [h,mul_zero]
  right;left;rw [h,hz];ring

theorem single_test (ht : t = 4) (hg : Off a r G)
    (ha : clearMarks (N 1) ≠ 0) (hb : clearMarks (N 2) = 0)
    (hj : j ∈ marks a r) (hj' : j ≠ r) (hA : read j (plugRoot a N) = clearMarks (N 1))
    (hl : 3*a+s < 4*r+j+w) (hu : 4*r+j+w < 3*a+s+1+r) : False := by
  subst t
  let i := 4*a+s+1-(4*r+j+w)
  have h : i ≤ a := by unfold i;omega
  have hv : a < i+r := by unfold i;omega
  have := D.repeated
  have hi := include_mark (r := r) (by omega) h hv
  have hi' : i ≠ r := by omega
  have he : 4*a+s+1 = 4*r+j+i+w := by unfold i;omega
  have hh := D.packet.two hj hj' hi he
  rw [hA,D.full_one i] at hh
  rcases h.eq_or_lt with hi|h
  · rw [hi,Three.read,D.absent,map_zero,ite_eq_left rfl,mul_one,zero_add,← two_mul] at hh
    exact mul_ne_zero two_ne_zero ha hh
  have h₁ : read i (N 1) = 0 := by
    by_contra hn
    have := (q.original (D.hit_one hi hi' hn)).2
    have := D.band.bounded j hj
    omega
  have hr := D.one_eq hi hi'
  rw [hg.vanish hi hi',h₁,hb,mul_zero,sub_zero,sub_zero] at hr
  rw [ite_eq_right h.ne,mul_zero,add_zero] at hh
  rcases D.root_choices (x := x) (by simp [D.left]) hi hi' h with h'|h' <;> rw [h'] at hr
  · exact ha (by linear_combination hh - hr)
  exact mul_ne_zero two_ne_zero ha (by linear_combination hh - hr)

theorem unmatched (ht : t = 4) (hw : w+8 ≤ 4*e) (hg : Off a r G) : False := by
  have hb : clearMarks (N 2) = 0 := not_not.mp fun hn => D.square_test ht hg hn
  subst t
  have := D.limits
  have := D.later
  have := D.newSize
  have := D.oldSize
  have := D.repeated
  have := D.room.outer
  have h₀ : clearMarks (N 0) = 0 := by
    by_contra hn
    have := (q.original (D.hit hn)).1
    omega
  have ha : clearMarks (N 1) ≠ 0 := by
    intro hn
    have hh := D.zero_eq
    rw [h₀,hn,hb,sub_self,add_zero] at hh
    exact hg.ne hh.symm
  have hl := (q.original (D.hit ha)).1
  rcases le_or_gt (4*r+z+w) (3*a+s) with h|h
  · refine D.single_test rfl hg ha hb D.top (by omega) ?_ (by omega) (by omega)
    rw [D.full_one,ite_eq_left rfl,mul_one,Three.read,D.absent,map_zero,zero_add]
  refine D.single_test rfl hg ha hb D.band.prev D.band.ordered.ne' ?_ h (by omega)
  have hh := D.one_eq D.band.prev D.band.ordered.ne'
  have hz : read z (N 1) = 0 := by
    by_contra hn
    have := (q.original (D.hit_one D.band.prev D.band.ordered.ne' hn)).2
    omega
  rw [hz,hb,D.old_root,hg.vanish D.band.prev D.band.ordered.ne'] at hh
  rw [D.full_one,ite_eq_right D.prev_lt.ne,mul_zero,add_zero]
  linear_combination hh

end Panel
end StanleyM3.Four
