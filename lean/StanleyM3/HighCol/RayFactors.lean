module
public import StanleyM3.HighCol.Ray

/-! Explicit first two cost coefficients along the radial substitution
and the top radial coefficient of a product of branch polynomials. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open M3 (Free Book)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)

variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z : ℚ} {F : R}
variable {l h u v : Multiset RTree} {x : RTree}

theorem ray_one_deriv (hd : Free a k d) (hk : d k = 1) (ε : ℕ) (Z : ℚ) (F : R) :
    ray a k ε Z (M3.part d 1 F) = ray a k ε Z (pderiv k (M3.part d 1 F)) := by
  have hh := hd.half
  induction F using MvPolynomial.induction_on with
  | C c => simp [M3.part, M3.cost, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    have he : M3.part d 1 (F+G) = M3.part d 1 F + M3.part d 1 G := by simp [M3.part]
    rw [he, map_add, map_add, map_add, hf, hg]
  | mul_X F i ih =>
    rw [M3.part, Pairing.cost_mul_p]
    split
    · next hi =>
      rw [pderiv_mul, map_add, map_mul, map_mul, map_mul]
      by_cases hki : i = k
      · subst i
        rw [hk, Nat.sub_self, Pairing.cost_partial, hk, ite_eq_right (by decide), pderiv_X_self,
          ray_k hh, map_zero (ray a k ε Z), mul_one, zero_mul, zero_add, map_one, mul_one]
      rw [pderiv_X_of_ne hki, map_zero, mul_zero, add_zero]
      by_cases hfree : i = a ∨ i = a-k
      · have he : d i = 0 := hfree.elim (fun h => h ▸ hd.x) (fun h => h ▸ hd.z)
        rw [he, Nat.sub_zero]
        exact congrArg (· * _) ih
      rw [ray_p, ite_eq_right (not_or.mp hfree).1, ite_eq_right (not_or.mp hfree).2,
        ite_eq_right hki, mul_zero, mul_zero]
    simp

theorem beam_zero (hd : Free a k d) (hx : x.order = a) (hn : number x (a-k) = ε) (Z : ℚ) :
    (beam a k ε d Z x.Q).coeff 0 = 1-X := by
  have e : x.Q = p a + M3.tailQ x := by rw [M3.tailQ, hx, add_comm, sub_add_cancel]
  rw [beam_coeff, e, show M3.part d 0 (p a + M3.tailQ x) =
    p a + M3.part d 0 (M3.tailQ x) by
      rw [M3.part, map_add, coeff_add, M3.cost_p, hd.x, pow_zero, mul_one, coeff_C_zero]; rfl,
    hd.tail hx, hn, map_add, ray_a, ray_origin hd.pos hd.half, map_neg, map_add, map_one]
  ring

theorem beam_one (hd : Free a k d) (hk : d k = 1) (hx : x.order = a)
    (hn : number x (a-k) = ε) (Z : ℚ) :
    (beam a k ε d Z x.Q).coeff 1 =
      C (label k x : ℚ) + C (((label k x : ℚ) + ε) * Z)*X := by
  have e : x.Q = p a + M3.tailQ x := by rw [M3.tailQ, hx, add_comm, sub_add_cancel]
  rw [beam_coeff, e, show M3.part d 1 (p a + M3.tailQ x) = M3.part d 1 (M3.tailQ x) by
    simp [M3.part, M3.cost_p, hd.x], ray_one_deriv hd hk]
  change ray a k ε Z (pderiv k ((scaled (M3.cost d) x).coeff 1)) = _
  rw [marked_k hd hk hx, hn, map_add, map_natCast, map_mul, map_add, map_natCast, map_natCast,
    ray_b hd.pos hd.half, map_mul, map_add, map_natCast, map_natCast, mul_assoc]
  rfl

theorem beam_forest_degree (hd : Free a k d) (hk : d k = 1)
    (ha : ∀ x ∈ l, x.order = a) (ε : ℕ) (Z : ℚ) (n : ℕ) :
    ((beam a k ε d Z (forest l)).coeff n).natDegree ≤ l.card := by
  induction l using Multiset.induction_on generalizing n with
  | empty =>
    rw [forest_zero, map_one, coeff_one]
    split <;> simp
  | @cons x l ih =>
    rw [forest_cons, map_mul, coeff_mul, Multiset.card_cons, add_comm]
    refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_mul_le_of_le ?_ ?_
    · exact ray_degree hd hk ε Z ((bounds x).1.trans_eq (ha x (Multiset.mem_cons_self ..))) _
    exact ih (fun y hy => ha _ (Multiset.mem_cons_of_mem hy)) _

theorem beam_forest_edge (hd : Free a k d) (hk : d k = 1)
    (ha : ∀ x ∈ l, x.order = a) (hc : ∀ x ∈ l, number x (a-k) = ε)
    (Z : ℚ) (hn : l.card ≤ n) :
    ((beam a k ε d Z (forest l)).coeff n).coeff l.card =
      if n = l.card then (l.map fun x => ((label k x : ℚ) + ε) * Z).prod else 0 := by
  induction l using Multiset.induction_on generalizing n with
  | empty =>
    rw [forest_zero, map_one, coeff_one, Multiset.card_zero, Multiset.map_zero, Multiset.prod_zero]
    split <;> simp
  | @cons x l ih =>
    have hx := ha x (Multiset.mem_cons_self ..)
    have hx' := hc x (Multiset.mem_cons_self ..)
    have ha' : ∀ y ∈ l, y.order = a := fun y hy => ha _ (Multiset.mem_cons_of_mem hy)
    have hc' : ∀ y ∈ l, number y (a-k) = ε := fun y hy => hc _ (Multiset.mem_cons_of_mem hy)
    rw [Multiset.card_cons] at hn
    rw [forest_cons, map_mul, coeff_mul, finsetSum_coeff, Multiset.card_cons,
      Multiset.map_cons, Multiset.prod_cons]
    have hd' := (bounds x).1.trans_eq hx
    have hs (i j : ℕ) :
        ((beam a k ε d Z x.Q).coeff i *
          (beam a k ε d Z (forest l)).coeff j).coeff (l.card+1) =
        ((beam a k ε d Z x.Q).coeff i).coeff 1 *
          ((beam a k ε d Z (forest l)).coeff j).coeff l.card := by
      rw [add_comm]
      exact coeff_mul_add_eq_of_natDegree_le (ray_degree hd hk ε Z hd' i)
        (beam_forest_degree hd hk ha' ε Z j)
    have hp : (1,n-1) ∈ Finset.antidiagonal n := by rw [Finset.mem_antidiagonal]; dsimp; omega
    rw [Finset.sum_eq_single_of_mem (1,n-1) hp, hs, beam_one hd hk hx hx' Z,
      coeff_add, coeff_C, ite_eq_right (by decide), coeff_mul_X, coeff_C_zero, zero_add,
      ih ha' hc' (by omega)]
    · split_ifs <;> first | omega | rfl | exact mul_zero _
    rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hij hne
    rw [hs]
    by_cases hi : 1 < i
    · rw [ray_tail hd hk ε Z hd' hi, zero_mul]
    rw [ih ha' hc' (by omega), ite_eq_right (by omega), mul_zero]

end StanleyM3.HighCol
