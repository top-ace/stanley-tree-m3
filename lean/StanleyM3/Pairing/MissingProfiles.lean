module
public import StanleyM3.Pairing.Completion

/-! For a missing mark, the lower profile is linear in z for one
paid occurrence and constant for two. The top profile at one paid
occurrence depends on just one mixed sum below its top degree. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {e t : ℕ} {f g : RTree → R}

theorem coeff_one_base (f : RTree → R) (hc : l.card = 3) :
    (linProd (offset k 0) f l).coeff 1 = (l.map f).sum := by
  obtain ⟨x,t₁,rfl,ht₁⟩ := peel hc
  obtain ⟨y,t₂,rfl,ht₂⟩ := peel ht₁
  obtain ⟨z,t,rfl,ht⟩ := peel ht₂
  rw [Multiset.card_eq_zero.mp ht]
  simp only [lin_coeff,lin_empty,lin_zero,product,offset,scalar,
    map_zero,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,
    Multiset.sum_cons,Multiset.sum_zero]
  ring

theorem coeff_one_mix (f : RTree → R) (hc : l.card = 3) :
    (linProd (offset k 1) f l).coeff 1 = (l.map f).sum -
      (l.map (label k)).sum * (l.map f).sum + (l.map fun z => label k z*f z).sum +
      (linProd (label k) f l).coeff 1 := by
  obtain ⟨x,t₁,rfl,ht₁⟩ := peel hc
  obtain ⟨y,t₂,rfl,ht₂⟩ := peel ht₁
  obtain ⟨z,t,rfl,ht⟩ := peel ht₂
  rw [Multiset.card_eq_zero.mp ht]
  simp only [lin_coeff,lin_empty,lin_zero,product,offset,scalar,
    map_one,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,
    Multiset.sum_cons,Multiset.sum_zero]
  ring

theorem profile_one (a k j e i : ℕ) (l h : Multiset RTree) (z : ℚ) :
    (profile a 3 k j e i l h 0 2 1).eval (scalar z) =
      -block a 3 k j e i l h 2 1 0 + scalar z*block a 3 k j e i l h 2 1 1 := by
  rw [profile,homPoly_eval,eval_sub,eval_neg,eval_one,eval_mul,eval_C,eval_X,
    show scalar 0 = 0 from map_zero _,zero_mul,sub_zero,homogeneous]
  norm_num [sum_range_succ]

theorem profile_two (a k j e i : ℕ) (l h : Multiset RTree) (z : ℚ) :
    (profile a 3 k j e i l h 0 2 2).eval (scalar z) =
      block a 3 k j e i l h 2 2 0 := by
  rw [profile,homPoly_eval,homogeneous]
  norm_num [sum_range_succ]

namespace Missing
variable (w : Missing a s k j b t n l h u)
include w

theorem mixed_zero_base :
    mixedCoeff l h (offset k 0) (paidMark k j n) 1 = 0 := by
  rw [mixedCoeff,coeff_sub,coeff_one_base _ w.lenL,coeff_one_base _ w.lenR]
  exact w.paid_sum

theorem mixed_one (hj : j ≤ k+n) :
    layer (mixedCoeff l h (offset k 1) (paidMark k j n) 1) (3*k) =
      deltaAt k l h (paidHead k j n) 1 := by
  have hf := sub_eq_zero.mp w.paid_sum
  have ht := sub_eq_zero.mp w.theta_sum
  rw [mixedCoeff,coeff_sub,coeff_one_mix _ w.lenL,coeff_one_mix _ w.lenR,hf,ht,
    add_sub_add_comm,add_sub_add_left_eq_sub,Connected.layer_add]
  rw [← w.probe.leading_mixed (q := 1) (by decide),show layer ((l.map fun z => label k z * paidMark k j n z).sum -
      (h.map fun z => label k z * paidMark k j n z).sum) (3*k) = 0 from w.mixed_vanish hj,
      zero_add,mixedCoeff,coeff_sub]

theorem test (hi : Prior l h k i) (hq : q < 3) (z : ℚ) :
    6 * layer (mixedCoeff l h (offset k z) (paidMark k j n) q) (3*k) +
      3 * (profile a 3 k j (k-n) i l h 0 2 q).eval (scalar z) =
      (1+scalar z)^(3-q) * (6 * deltaAt k l h (paidHead k j n) q) := by
  have he := congrArg (eval (scalar z)) (w.probe.profile_identity hi hq)
  rw [eval_add,eval_mul,eval_natCast,w.probe.clean_profile z hq.le,
    eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X] at he
  norm_num [Nat.factorial] at he
  exact he

end Missing
end StanleyM3.Pairing

