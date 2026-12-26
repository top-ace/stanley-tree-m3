module
public import StanleyM3.Three.Read

/-! Convert nonzero readings of stripped columns into lower and upper
bounds in the original weights. For the monic product the upper bound
does not include the smaller forest. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne)

theorem mark_absent (a : ℕ) (F : R) (j : ℕ) :
    pderiv a ((mark a F).coeff j) = 0 := by
  induction F using MvPolynomial.induction_on generalizing j with
  | C c =>
    rw [show mark a (MvPolynomial.C c) = C (MvPolynomial.C c) by
      simp [mark,algebraMap_apply,MvPolynomial.algebraMap_eq],coeff_C]
    split <;> simp
  | add _ _ ih ih' => rw [map_add,coeff_add,map_add,ih,ih',add_zero]
  | mul_X F i ih =>
    change pderiv a ((mark a (F*p i)).coeff j) = 0
    by_cases he : i=a
    · rw [he,map_mul,mark_self,mul_comm]
      cases j with
      | zero => rw [coeff_X_mul_zero,map_zero]
      | succ j => rw [coeff_X_mul,ih]
    rw [map_mul,mark_ne he,coeff_mul_C,pderiv_mul,ih,
      show pderiv a (p i)=0 from pderiv_X_of_ne he,zero_mul,mul_zero,add_zero]

theorem layer_hit (he : slice w (pd r t F) ≠ 0) : layer F (t*r+w) ≠ 0 := by
  apply layer_after_pd
  intro hh
  exact he (by rw [slice,geom_coeff,hh,map_zero])

theorem layer_hit_one (he : slice w (pderiv i (pd r t F)) ≠ 0) :
    layer F (t*r+(i+w)) ≠ 0 := by
  apply layer_after_pd
  have hh := layer_hit (r := i) (t := 1) (F := pd r t F) he
  rwa [one_mul] at hh

theorem core_weight (q : Alpha a 3 s c k l h u v)
    (he : layer (coreCol a l h j) i ≠ 0) : j*a+i ≤ 3*a := by
  by_contra! hn
  apply he
  apply coeff_bound _ (by rw [mul_comm a,add_comm i];exact hn)
  rw [M3.core,map_sub]
  apply (natDegree_sub_le ..).trans
  apply max_le
  · exact (forest_bound _).1.trans_eq (by rw [total_equal q.left,q.lenL])
  exact (forest_bound _).1.trans_eq (by rw [total_equal q.right,q.lenR])

namespace Stripped
variable (P : Stripped q r z S x w t G N)
include P

theorem absent (ha : a ∈ S) (j : ℕ) : pderiv a (N j) = 0 := by
  have hh := congrArg (pderiv a) (P.core j)
  rw [free_pd ha (P.above ha),coreCol,mark_absent,map_zero,coeff_zero,
    pd_extra (by have := P.ordered;have := P.top;omega : a ≠ r)] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero _))

theorem core_read (i : ℕ) :
    slice w (pd r t (coreCol a l h i)) = (t.factorial:ℚ[X]) * clearMarks (N i) :=
  full_extraction (fun _ h => P.above h) P.mem (P.core i)

theorem base_read (i : ℕ) :
    slice w (pd r t (col a l h u v i)) = (t.factorial:ℚ[X]) * clearMarks (N i) := by
  rw [full_extraction (fun _ h => P.above h) P.mem (P.whole i),map_mul,
    clear_minor (fun _ h => P.above h),mul_one]

theorem base_hit (he : clearMarks (N i) ≠ 0) : layer (col a l h u v i) (t*r+w) ≠ 0 := by
  apply layer_hit
  rw [P.base_read]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

theorem base_only (hi : clearMarks (N i) ≠ 0) (hj : clearMarks (N j) ≠ 0) : i=j :=
  q.unique_column (P.base_hit hi) (P.base_hit hj)

theorem base_bounds (he : clearMarks (N i) ≠ 0) :
    2*a+s < i*a+(t*r+w) ∧ i*a+(t*r+w) ≤ 3*a := by
  refine ⟨(q.original (P.base_hit he)).1,core_weight q ?_⟩
  apply layer_hit
  rw [P.core_read]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

theorem hit (hi : i ∈ S) (hi' : i ≠ r) (h₀ : clearMarks (N j) = 0)
    (he : read i (N j) ≠ 0) : layer (col a l h u v j) (t*r+(i+w)) ≠ 0 := by
  apply layer_hit_one
  rw [marked_extraction (fun _ h => P.above h) P.mem (P.whole j) hi hi']
  change _ * read i (N j*minor S u) ≠ 0
  rw [read_mul,h₀,clear_minor (fun _ h => P.above h),mul_one,zero_mul,add_zero]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

theorem upper (hi : i ∈ S) (hi' : i ≠ r)
    (he : read i (N j) ≠ 0) : j*a+(t*r+(i+w)) ≤ 3*a := by
  apply core_weight q
  apply layer_hit_one
  rw [marked_extraction (fun _ h => P.above h) P.mem (P.core j) hi hi']
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

theorem upper_next (he : read r (N j) ≠ 0) : j*a+((t+1)*r+w) ≤ 3*a := by
  apply core_weight q
  apply layer_hit
  rw [slice,← clear_coeff (S := S) (fun _ h => P.above h),
    ← free_pd_iter P.mem P.big,P.core,clear_next P.big]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

end Stripped
end StanleyM3.Three

