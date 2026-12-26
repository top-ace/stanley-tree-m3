module
public import StanleyM3.Four.Panel

/-! First and second derivatives of the stripped quadratic.
The original weight interval is applied before substituting the
genuine root. It allows at most one root power at each reading. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Four
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint StanleyM3.Three

variable {a s c k i j n d b r z t e w : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a 4 s c k l h u v} {P : Record q} {strong : Bool}
variable {A B F G : R} {N : ℕ → R}

open MvPolynomial (pderiv)

namespace Panel
variable (D : Panel P strong e r z x w t G N)
include D

theorem hit (hn : clearMarks (N j) ≠ 0) :
    layer (col a l h u v j) (t*r+w) ≠ 0 := by
  apply layer_hit
  rw [full_extraction (fun _ => D.band.above) D.band.mem (D.column j)]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hn

theorem hit_one (hi : i ∈ marks a r) (hi' : i ≠ r) (hn : read i (N j) ≠ 0) :
    layer (col a l h u v j) (t*r+(i+w)) ≠ 0 := by
  apply layer_hit_one
  rw [marked_extraction (fun _ => D.band.above) D.band.mem (D.column j) hi hi']
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hn

theorem double_lower (hn : read2 z z (N 0) ≠ 0) :
    3*a+s < t*r+2*z+w := by
  have hh : slice w (pderiv z (pderiv z (pd r t (col a l h u v 0)))) ≠ 0 := by
    rw [extra_two (fun _ => D.band.above) D.band.mem (D.column 0) D.band.prev
      D.band.ordered.ne' D.band.prev D.band.ordered.ne']
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hn
  have he : layer (col a l h u v 0) (t*r+(z+(z+w))) ≠ 0 := by
    apply Pairing.layer_after_pd
    have ht := layer_hit_one (r := z) (t := 1) (F := pd r t (col a l h u v 0)) hh
    rwa [one_mul] at ht
  have ht := (q.original he).1
  omega

theorem absent (j) : pderiv a (N j) = 0 := by
  have hh := congrArg (pderiv a) (D.column j)
  rw [free_pd D.top (D.band.above D.top),col,mark_absent,map_zero,coeff_zero,
    pd_extra (by have := D.band.big;have := D.repeated;omega : a ≠ r)] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero _))

theorem old_root : read z (root (marks a r) x) = -1 := D.old_read (by simp [D.left])

theorem second_root (hi : i ∈ marks a r) :
    read2 z i (root (marks a r) x) = 0 := by
  have ho := q.left _ D.left
  have := D.band.bounded _ hi
  have := D.band.high
  have hm : pderiv z (pderiv i (tailQ x)) = 0 :=
    Connected.pderiv_of_degree ((pd_bound (Obstruction.tail_bound ho) i).trans_lt (by omega))
  rw [root,coeff_neg,read2_neg,entries,HighCol.scaled,
    read2_free (fun _ => D.band.above) D.band.prev hi,slice,hm,map_zero geom,coeff_zero,neg_zero]

theorem zero_eq : clearMarks (N 0) - clearMarks (N 1) + clearMarks (N 2) = clearMarks G := by
  have he := congrArg clearMarks D.equation
  rw [map_add,map_add,map_mul,map_mul,map_pow,clear_root (fun _ => D.band.above)] at he
  linear_combination he

theorem single_split (hi : i ∈ marks a r) (hi' : i ≠ r) :
    read i (N 0) = 0 ∨ read i (N 1) = 0 := by
  by_cases h : read i (N 0) = 0
  · exact .inl h
  exact .inr (not_not.mp (fun hh => (by decide : (0:ℕ) ≠ 1)
    (q.unique_column (D.hit_one hi hi' h) (D.hit_one hi hi' hh))))

theorem n₂ (hi : i ∈ marks a r) (hi' : i ≠ r) : pderiv i (N 2) = 0 :=
  thin_limit (D.bound 2) (by rw [D.cost_two hi hi']; have := D.power;omega)

theorem one_eq (hi : i ∈ marks a r) (hi' : i ≠ r) :
    read i (N 0) - read i (N 1) +
      (clearMarks (N 1)-2*clearMarks (N 2))*read i (root (marks a r) x) = read i G := by
  have h₂ : read i (N 2) = 0 := by rw [Three.read,D.n₂ hi hi',map_zero]
  rw [← D.equation,read_add,read_add,read_mul,read_mul,read_sq,h₂,clear_root (fun _ => D.band.above)]
  ring

theorem two_eq (hi : i ∈ marks a r) (hi' : i ≠ r) :
    read2 z i (N 0) - read i (N 1) +
      (read z (N 1)-2*clearMarks (N 2))*read i (root (marks a r) x) = read2 z i G := by
  let B := root (marks a r) x
  have h₂ : read i (N 2) = 0 := by rw [Three.read,D.n₂ hi hi',map_zero]
  have h₂' : read z (N 2) = 0 := by rw [Three.read,D.n₂ D.band.prev D.band.ordered.ne',map_zero]
  have h₂'' : read2 z i (N 2) = 0 := by rw [read2,D.n₂ hi hi',Three.read,map_zero,map_zero]
  have h₁ : read2 z i (N 1) = 0 :=
    read2_thin (D.bound 1)
      (by rw [D.cost_two hi hi',D.cost_two D.band.prev D.band.ordered.ne']; have := D.power;omega)
  have hs : read2 z i (B^2) = -2*read i B := by
    rw [sq,read2_mul,show B = _ from rfl,D.second_root hi,D.old_root]
    ring
  rw [← D.equation,read2_add,read2_add,read2_mul,read2_mul,D.second_root hi,D.old_root,
    h₁,h₂,h₂',h₂'',hs]
  unfold B
  ring

theorem full_one (i : ℕ) :
    read i (plugRoot a N) = read i (N 0) + clearMarks (N 1) * (if i=a then 1 else 0) :=
  plug_first (D.band.above D.top) _ _

theorem full_two (i : ℕ) :
    read2 i z (plugRoot a N) =
      read2 z i (N 0) + read z (N 1) * (if i=a then 1 else 0) := by
  rw [plug_second (D.band.above D.top) D.prev_lt,read2,Three.read,MvPolynomial.pderiv_comm i z]
  rfl

end Panel
end StanleyM3.Four
