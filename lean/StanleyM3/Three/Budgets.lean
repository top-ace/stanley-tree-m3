module
public import StanleyM3.Three.Capacity

/-! Bounds on the columns of the three-factor product and on
the remaining degree after a prescribed power of a mark. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open HighCol (factors)
open MvPolynomial (pderiv)
variable {z w : ℕ} {S : Finset ℕ} {d' : ℕ → ℕ}

theorem factor_slots {f : RTree → R[X]} (hf : ∀ x ∈ l, Sparse d' 2 (f x)) (i : ℕ) :
    Sparse d' (2*(l.card-i)) ((factors f l).coeff i) := by
  induction l using Multiset.induction_on generalizing i with
  | empty =>
    rw [HighCol.factors,Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split
    · exact (Sparse.one d').mono (Nat.zero_le _)
    exact Sparse.zero _ _
  | cons x l ih =>
    have hx := hf x (by simp)
    have hh := ih (fun y hy => hf y (by simp [hy]))
    rw [HighCol.factors_cons,add_mul,coeff_add,coeff_C_mul,Multiset.card_cons]
    cases i with
    | zero =>
      rw [coeff_X_mul_zero,zero_add]
      exact (hx.mul (hh 0)).mono (by omega)
    | succ i =>
      rw [coeff_X_mul,Nat.add_sub_add_right]
      apply (hh i).add
      by_cases hi : i < l.card
      · exact (hx.mul (hh (i+1))).mono (by omega)
      have hd := degree_factors f l
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (factors f l).natDegree < i+1),mul_zero]
      exact Sparse.zero _ _

theorem thin_cost (hi : charge r z i = n) : Thin (charge r z) n (p i) := by
  rw [Thin,cost_p,hi];exact natDegree_C_mul_X_pow_le ..

theorem thin_pd (h : Thin d' n F) (he : pderiv i F ≠ 0) :
    (cost d' (pderiv i F)).natDegree + d' i ≤ n := by
  have hx := leadingCoeff_ne_zero.mpr (nonzero_cost d' he)
  let w := (cost d' (pderiv i F)).natDegree
  have hv : (cost d' F).coeff (w+d' i) ≠ 0 := by
    intro e
    have hh := cost_partial d' F (w+d' i) i
    rw [e,map_zero,ite_eq_left (Nat.le_add_left ..),Nat.add_sub_cancel] at hh
    exact hx hh.symm
  exact (le_natDegree_of_ne_zero hv).trans h

theorem thin_limit (h : Thin d' n F) (hi : n < d' i) : pderiv i F = 0 := by
  by_contra he
  have := thin_pd h he
  omega

theorem thin_after (h : Thin d' n F) (i : ℕ) : Thin d' (n-d' i) (pderiv i F) := by
  by_cases he : pderiv i F = 0
  · simp [he,Thin]
  have := thin_pd h he
  rw [Thin];omega

theorem thin_extract (h : Thin d' n (p r ^ t * F)) :
    Thin d' (n-t*d' r) F := by
  by_cases hf : F = 0
  · simp [Thin,hf]
  have hp : p r ≠ 0 := MvPolynomial.X_ne_zero _
  have hc := nonzero_cost d' hp
  have he := nonzero_cost d' hf
  have hz : (cost d' (p r)).natDegree = d' r := by rw [cost_p,natDegree_C_mul_X_pow _ _ hp]
  rw [Thin,map_mul,map_pow,natDegree_mul (pow_ne_zero _ hc) he,natDegree_pow,hz] at h
  rw [Thin];omega

namespace Band
variable (w₀ : Band a r z S)
include w₀

theorem mark_price : charge r z r = 1 := by simp [charge,w₀.ordered]

theorem top_price : charge r z z = 2 := by simp [charge,not_lt.mpr w₀.ordered.le]

theorem minor (q : Alpha a m s c k l h u v) (hs : u ≠ v → s < z ∧ s < 2*r) :
    Sparse (Disjoint.indicator r) 1 (free S (forest u-forest v)) := by
  by_cases hu : u=v
  · rw [hu,sub_self,map_zero];exact Sparse.zero _ _
  obtain ⟨hs₁,hs₂⟩ := hs hu
  have hu' (t : Multiset RTree) (ht : total t = s) :
      Sparse (Disjoint.indicator r) 1 (free S (forest t)) := by
    have hh := (forest_bound t).1.trans_eq ht
    have hr := w₀.big
    have h₀ : Disjoint.indicator r 0 = 0 := ite_eq_right (by omega)
    have h₁ : Disjoint.indicator r 1 = 0 := ite_eq_right (by omega)
    have h₂ (i) : Disjoint.indicator r i ≤ charge r z i := by
      unfold Disjoint.indicator charge;split_ifs <;> omega
    apply (w₀.sparse h₀ h₁ h₂ (hh.trans (q.small_lt.trans q.smaller).le)).mono
    unfold slots;split_ifs <;> omega
  rw [map_sub]
  exact Sparse.sub (hu' u q.totL) (hu' v q.totR)

theorem columns (q : Pair a m s l h u v) (i : ℕ) :
    Sparse (charge r z) (2*(m-i)) ((Main S l h).coeff i) := by
  have hb := w₀.big
  have he (x : RTree) (hx : x.order = a) : Sparse (charge r z) 2 (entries S x) :=
    (w₀.sparse (by simp [charge,show 0 < r by omega]) (by simp [charge,hb])
      (fun _ => le_rfl) (Obstruction.tail_bound hx)).mono (slots_bound _)
  rw [Main,coeff_sub]
  apply Sparse.sub
  · rw [← q.lenL]
    exact factor_slots (fun _ hx => he _ (q.left _ hx)) i
  rw [← q.lenR]
  exact factor_slots (fun _ hx => he _ (q.right _ hx)) i

end Band
end StanleyM3.Three

