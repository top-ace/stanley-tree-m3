module
public import StanleyM3.M3.Tangent

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne)
open Connected (pderiv_Q_short pderiv_forest pderiv_P)

theorem layer_pure_zero (h : Pure n F) (hi : i ≠ n) : layer F i = 0 := by
  rw [layer,h,coeff_C_mul_X_pow,ite_eq_right hi]

theorem layers_agree (h : Agree n F 0) (hi : i < n) : layer F i = 0 :=
  agree_zero.mp h _ hi

theorem tail_mark (hx : x.order = a) (hd : 0 < d) (hl : d < a)
    (hc : ∀ z ∈ x.children, z.order < a-d) :
    pderiv (a-d) (tailQ x) = layer x.P d := by
  subst a
  rw [tailQ,map_sub,p,pderiv_X_of_ne (by omega),sub_zero,pderiv_Q_short hl hc]

theorem tail_tangent (hx : x.order = a) (hy : y.order = a) (hne : x ≠ y)
    (hd : 0 < d) (hl : d < a)
    (hc : ∀ z ∈ x.children, z.order < a-d) (hc' : ∀ z ∈ y.children, z.order < a-d)
    (h : Agree d x.P y.P) :
    Tangent (a-d) (rho x y) (if rho x y = d then 1 else 0) (tailQ y-tailQ x) := by
  have hs := rho_start hx hy hne
  refine ⟨hs.1,?_⟩
  rw [map_sub,tail_mark hy hd hl hc',tail_mark hx hd hl hc,
    ← show layer (y.P-x.P) d = layer y.P d - layer x.P d by simp [layer]]
  have hu := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun e => hne (P_injective e.symm)))
  have hu' : Starts (rho x y) (y.P-x.P) := hu
  have hv : d ≤ rho x y := (agree_sub.mpr h.symm).le_first hu.ne
  split
  · rename_i he
    rw [one_smul]
    apply Agree.trans _ ((((tail_prefix hy).sub (tail_prefix hx)).symm).mono (rho_lt hx hy hne))
    rw [he] at hu' ⊢
    intro i hi
    rw [layer,layer_pure,coeff_C_mul_X_pow]
    split
    · subst i; rfl
    exact (layers_agree hu'.1 (by omega)).symm
  · rw [zero_smul,layers_agree hu'.1 (by omega)]
    exact Agree.refl _ _

theorem eval_derivative {f : R[X]} (hd : f.natDegree ≤ m) (hA : Agree 1 (pderiv r A) 0)
    (hf : ∀ j ≤ m, Agree e (f.coeff j) 0)
    (hg : ∀ j ≤ m, Agree (e+1) (pderiv r (f.coeff j)) 0) :
    Agree (e+1) (pderiv r (f.eval A)) 0 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),map_sum]
  apply agree_sum_zero
  intro j hj
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [pderiv_mul]
  exact ((hg j h).vanish_left _).vanish_add ((hf j h).vanish_mul (derivative_power hA j))

theorem deriv_smaller (ha : ∀ x ∈ l, x.order = a)
    (hc : ∀ x ∈ l, ∀ z ∈ x.children, z.order < r) (hr : r < a) :
    pderiv r (l.map tailQ).sum = pderiv r (l.map U).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,
      map_add,map_add,ih (fun y hy => ha y (by simp [hy])) (fun y hy => hc y (by simp [hy])),
      tailQ,map_sub,Q_eq,map_add,pderiv_P (hc x (by simp)),zero_add,p,ha x (by simp),
      pderiv_X_of_ne hr.ne',sub_zero]

end StanleyM3.M3
