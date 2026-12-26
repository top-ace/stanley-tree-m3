module
public import StanleyM3.Four.Readings

/-! A repeated auxiliary mark gives the completion test
2 [∂ᵢ∂z] + [∂z²] = 0. For a matched new type the first surviving
power is v³. The root evaluation forces the xz and z² companion
terms to have the same coefficient. -/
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

/-- Complete z² vᵗ. The additional index may be the old index itself. -/
theorem double_test (hm : read z (N 1) ≠ 0)
    (hzz : read2 z z (N 0) = read z (N 1) ∨ read2 z z (N 0) = 2*read z (N 1))
    (hr : t*r+2*z+w < 3*a+s+1+r)
    (hc : ∀ i ∈ marks a r, i ≠ r → i < a →
      read2 z i (N 0) = 0 ∨ read2 z i (N 0) = read z (N 1) ∨
      read2 z i (N 0) = 2*read z (N 1)) : False := by
  have hl := D.double_lower (hzz.elim (fun h => h.trans_ne hm)
    (fun h => h.trans_ne (mul_ne_zero two_ne_zero hm)))
  let i := 4*a+s+1-(t*r+2*z+w)
  have ha : i ≤ a := by unfold i;omega
  have hv : a < i+r := by unfold i;omega
  have := D.repeated
  have hi := include_mark (r := r) (by omega) ha hv
  have hj : i ≠ r := by omega
  have he := D.packet.three D.band.prev D.band.ordered.ne' hi hj (by unfold i;omega)
  rw [D.full_two i,D.full_two z,ite_eq_right D.prev_lt.ne,mul_zero,add_zero] at he
  have hx : ∃ n : ℕ, read2 z i (N 0) + read z (N 1) * (if i=a then 1 else 0) =
      (n:ℚ[X])*read z (N 1) := by
    rcases ha.eq_or_lt with h|h
    · refine ⟨1,?_⟩
      rw [h,ite_eq_left rfl,read2,D.absent,Three.read,map_zero,map_zero,zero_add,
        mul_one,Nat.cast_one,one_mul]
    rw [ite_eq_right h.ne,mul_zero,add_zero]
    rcases hc i hi hj h with h|h|h
    · exact ⟨0,by rw [h,Nat.cast_zero,zero_mul]⟩
    · exact ⟨1,by rw [h,Nat.cast_one,one_mul]⟩
    exact ⟨2,by rw [h,Nat.cast_ofNat]⟩
  obtain ⟨n,hn⟩ := hx
  rw [hn] at he
  rcases hzz with hzz|hzz <;> rw [hzz] at he
  · apply mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : 2*n+1 ≠ 0)) hm
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    linear_combination he
  apply mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : 2*n+2 ≠ 0)) hm
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination he

theorem zero_columns (hg : clearMarks G = 0) :
    clearMarks (N 0) = 0 ∧ clearMarks (N 1) = 0 ∧ clearMarks (N 2) = 0 := by
  have hh := D.zero_eq.trans hg
  have hu (i j) (hi : clearMarks (N i) ≠ 0) (hn : i ≠ j) : clearMarks (N j) = 0 :=
    not_not.mp fun hj => hn (q.unique_column (D.hit hi) (D.hit hj))
  have h₀ : clearMarks (N 0) = 0 := by
    by_contra h
    rw [hu 0 1 h (by decide),hu 0 2 h (by decide),sub_zero,add_zero] at hh
    contradiction
  have h₁ : clearMarks (N 1) = 0 := by
    by_contra h
    rw [h₀,hu 1 2 h (by decide),zero_sub,add_zero,neg_eq_zero] at hh
    contradiction
  rw [h₀,h₁,sub_self,zero_add] at hh
  exact ⟨h₀,h₁,hh⟩

theorem matched (ht : t = 3) (hw : w+8 ≤ P.d+3*e) (hg : On a r z G) : False := by
  have := D.limits
  have := D.later
  have := D.newSize
  have := D.oldSize
  have := D.repeated
  have := D.room.outer
  subst t
  obtain ⟨_,h₁,h₂⟩ := D.zero_columns hg.zero
  have hz : read z (N 0) = 0 := by
    by_contra hn
    have := (q.original (D.hit_one D.band.prev D.band.ordered.ne' hn)).1
    omega
  have hi (i) (h : i ∈ marks a r) (hj : i ≠ r) : read i (N 0) - read i (N 1) = read i G := by
    simpa only [h₁,h₂,mul_zero,sub_self,zero_mul,add_zero] using D.one_eq h hj
  have hh (i) (h : i ∈ marks a r) (hj : i ≠ r) :
      read2 z i (N 0) - read i (N 1) +
        read z (N 1)*read i (root (marks a r) x) = 0 := by
    simpa only [h₂,mul_zero,sub_zero,hg.second i h hj] using D.two_eq h hj
  have he := hi _ D.band.prev D.band.ordered.ne'
  rw [hz,zero_sub] at he
  have hm : read z (N 1) ≠ 0 := neg_ne_zero.mp (he.trans_ne hg.ne)
  refine D.double_test hm (.inr ?_) (by omega) ?_
  · have hv := hh _ D.band.prev D.band.ordered.ne'
    rw [D.old_root] at hv
    linear_combination hv
  intro i him hj ha
  have hr := hh i him hj
  have hv : read i (N 1) = 0 ∨ read i (N 1) = read z (N 1) := by
    rcases D.single_split him hj with h|h
    · have hs := hi i him hj
      rw [h,zero_sub] at hs
      rcases hg.first i him hj with hv|hv
      · exact .inl (neg_eq_zero.mp (hs.trans hv))
      exact .inr (neg_injective (hs.trans (hv.trans he.symm)))
    exact .inl h
  rcases hv with h|h <;> rcases D.root_choices (x := x) (by simp [D.left]) him hj ha with h'|h' <;>
    rw [h,h'] at hr
  · left;linear_combination hr
  · right;left;linear_combination hr
  · right;left;linear_combination hr
  right;right;linear_combination hr

end Panel
end StanleyM3.Four
