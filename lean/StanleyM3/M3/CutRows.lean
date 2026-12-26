module
public import StanleyM3.M3.Completion
public import Mathlib.Algebra.Polynomial.Derivative
@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open HFT (cut)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne constantCoeff)
open Connected (pderiv_forest)

theorem cut_subst (hr : r < a) (F : R) :
    cut r (subst a 0 F) = cut r F := by
  have he : (cut r).comp (subst a 0) = cut r := by
    apply MvPolynomial.algHom_ext
    intro i
    change cut r (subst a 0 (p i)) = cut r (p i)
    by_cases e : i = a
    · subst i; rw [subst_at,map_zero]; simp [p,cut,hr.not_ge]
    rw [subst_ne _ e]
  exact DFunLike.congr_fun he F

theorem cut_const (r : ℕ) (F : R) : constantCoeff (cut r F) = constantCoeff F := by
  induction F using MvPolynomial.induction_on with
  | C x => simp [cut]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]
  | mul_X F i ih =>
    rw [map_mul,map_mul,ih,map_mul]
    simp only [cut,MvPolynomial.aeval_X]
    split <;> simp [p]

theorem mark_deriv (F : R) (a : ℕ) :
    mark a (pderiv a F) = derivative (mark a F) := by
  induction F using MvPolynomial.induction_on with
  | C q => simp [mark,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X F i h =>
    rw [pderiv_mul,map_add,map_mul,map_mul,h,map_mul,derivative_mul]
    by_cases e : i = a
    · subst i; rw [pderiv_X_self,map_one,mark_self,derivative_X]
    rw [pderiv_X_of_ne e,map_zero,mark_ne e,derivative_C]

theorem mark_pd (F : R) (a j : ℕ) :
    mark a (pd a j F) = derivative^[j] (mark a F) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,mark_deriv,ih,Function.iterate_succ_apply']

theorem cut_pd (hr : r < a) (F : R) (j : ℕ) :
    cut r (pd a j F) = j.factorial • cut r ((mark a F).coeff j) := by
  rw [← cut_subst hr,← mark_eval,mark_pd,← coeff_zero_eq_eval_zero,coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

theorem top_deriv (hx : x.order = a) : pderiv a x.Q = 1 := by
  subst a
  simpa [P_zero] using Connected.pderiv_Q_short (x:=x) (j:=0) x.order_pos
    (fun z hz => by rw [Nat.sub_zero];exact child_lt hz)

theorem common_deriv (hl : ∀ x ∈ l, x.order = a)
    (he : ∀ x ∈ l, pderiv b x.Q = E) :
    pderiv b (forest l) = E * pderiv a (forest l) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    rw [forest_cons,pderiv_mul,pderiv_mul,he x (by simp),top_deriv (hl x (by simp)),
      ih (fun y hy => hl y (by simp [hy])) (fun y hy => he y (by simp [hy]))]
    ring

theorem product_deriv (hl : ∀ x ∈ l, x.order = a)
    (he : ∀ x ∈ l, pderiv b x.Q = E)
    (hs : ∀ x ∈ u, x.order < b) (hb : b ≤ a) :
    pderiv b (forest l*forest u) = E * pderiv a (forest l*forest u) := by
  rw [pderiv_mul,pderiv_mul,common_deriv hl he,pderiv_forest hs,
    pderiv_forest (show ∀ x ∈ u, x.order < a from fun z h => (hs z h).trans_le hb)]
  ring

theorem Prepared.relation (q : Pair a m s l h u v) (f : Prepared a r l h u v)
    (hx : x ∈ l) (hr : r < b) (hb : b ≤ a) :
    pderiv b (delta l h u v) = pderiv b x.Q * pderiv a (delta l h u v) := by
  have he (y) (hy : y ∈ l+h) : pderiv b y.Q = pderiv b x.Q := by
    have hh := f.marked (a-b) (by omega) y hy x (by simp [hx])
    simpa [Nat.sub_sub_self hb] using hh
  rw [delta,map_sub,map_sub,product_deriv q.left (fun z hz => he z (by simp [hz]))
    (fun z hz => (f.small z (by simp [hz])).trans_lt hr) hb,
    product_deriv q.right (fun z hz => he z (by simp [hz]))
    (fun z hz => (f.small z (by simp [hz])).trans_lt hr) hb,mul_sub]

end StanleyM3.M3
