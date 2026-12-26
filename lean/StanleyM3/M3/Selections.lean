module
public import StanleyM3.M3.Mixed

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_comm)
variable {t : ℕ}

/-- Elementary symmetric functions retain every copy of a repeated child. -/
def sel (f : RTree → R) (l : Multiset RTree) (t : ℕ) :=
  ((l.map fun x => (1:R[X])+X*C (f x)).prod).coeff t

theorem sel_cons (f : RTree → R) (x : RTree) (l : Multiset RTree) (t : ℕ) :
    sel f (x ::ₘ l) (t+1) = sel f l (t+1) + f x * sel f l t := by
  simp only [sel,Multiset.map_cons,Multiset.prod_cons,add_mul,one_mul,coeff_add,
    mul_assoc,coeff_X_mul,coeff_C_mul]

theorem sel_zero (f : RTree → R) (l : Multiset RTree) : sel f l 0 = 1 := by
  induction l using Multiset.induction_on with
  | empty => simp only [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one]; norm_num
  | cons x l ih =>
    unfold sel at *
    rw [Multiset.map_cons,Multiset.prod_cons,add_mul,one_mul,mul_assoc,coeff_add,coeff_X_mul_zero,
      add_zero,ih]

theorem sel_one (f : RTree → R) (l : Multiset RTree) : sel f l 1 = (l.map f).sum := by
  induction l using Multiset.induction_on with
  | empty => simp only [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one,Multiset.sum_zero]; norm_num
  | cons x l ih =>
    rw [sel_cons f x l 0,sel_zero,ih,mul_one,add_comm,Multiset.map_cons,Multiset.sum_cons]

theorem sel_two (f : RTree → R) (l : Multiset RTree) :
    2*sel f l 2 = (l.map f).sum^2 - (l.map fun x => f x^2).sum := by
  induction l using Multiset.induction_on with
  | empty => simp only [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one,Multiset.sum_zero]; norm_num
  | cons x l ih =>
    rw [sel_cons f x l 1,sel_one,Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,
      Multiset.sum_cons,mul_add,ih]
    ring

theorem pd_affine (ha : pderiv a E = 0) (he : pderiv a F = E) (G : R) (j : ℕ) :
    pd a j (F*G) = F*pd a j G + j • (E*pd a (j-1) G) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pd_succ,ih,map_add,map_nsmul,pderiv_mul,pderiv_mul,he,ha,zero_mul,zero_add,
      Nat.add_sub_cancel,pd_succ a j G]
    cases j with
    | zero => simp [add_comm]
    | succ j =>
      rw [Nat.add_sub_cancel,pd_succ a j,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_succ,Nat.cast_succ]
      push_cast; ring

theorem pd_smul (a j k : ℕ) (F : R) : pd a j (k • F) = k • pd a j F := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,ih,map_nsmul,pd_succ]

theorem pd_add (a j : ℕ) (F G : R) : pd a j (F+G) = pd a j F + pd a j G := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,ih,map_add,pd_succ,pd_succ]

def slope (r : ℕ) (x : RTree) := pderiv r x.Q

theorem slope_bound (hx : x.order = a) (r : ℕ) :
    (wt (slope r x)).natDegree ≤ a-r := pd_bound ((bounds _).1.trans_eq hx) r

theorem slope_const (hx : x.order = a) (hr : a < 2*r) : pderiv r (slope r x) = 0 :=
  Connected.pderiv_of_degree ((slope_bound hx _).trans_lt (by omega))

theorem mix_cons (hx : x.order = a) (hr : a < 2*r) (l : Multiset RTree) (j t : ℕ) :
    mix a r j t (forest (x ::ₘ l)) =
      x.Q * mix a r j t (forest l) + t • (slope r x * mix a r j (t-1) (forest l)) +
        j • mix a r (j-1) t (forest l) := by
  unfold mix
  rw [forest_cons,pd_affine MvPolynomial.pderiv_one (top_deriv hx),one_mul,pd_add,
    pd_affine (slope_const hx hr) rfl,pd_smul]

theorem mix_over (hl : ∀ x ∈ l, x.order = a) (hr : a < 2*r) (hj : l.card < j+t) :
    mix a r j t (forest l) = 0 := by
  induction l using Multiset.induction_on generalizing j t with
  | empty =>
    rw [Multiset.card_zero] at hj
    cases j with
    | zero =>
      cases t with
      | zero => omega
      | succ t =>
        rw [forest_zero,mix,pd_zero,pd,Function.iterate_succ_apply,MvPolynomial.pderiv_one]
        exact pd_zero_poly _ _
    | succ j =>
      rw [forest_zero,mix,show pd a (j+1) 1 = pd a j (pderiv a 1) from rfl,MvPolynomial.pderiv_one]
      change pd r t (pd a j 0) = 0
      rw [pd_zero_poly,pd_zero_poly]
  | cons x l ih =>
    rw [Multiset.card_cons] at hj
    have ih' := fun j t => ih (j:=j) (t:=t) (fun y hy => hl y (by simp [hy]))
    rw [mix_cons (hl _ (by simp)) hr,ih' j t (by omega),ih' j (t-1) (by omega),
      ih' (j-1) t (by omega)]
    simp

theorem mix_top (hl : ∀ x ∈ l, x.order = a) (hr : a < 2*r) (hj : j+t = l.card) :
    mix a r j t (forest l) = (j.factorial*t.factorial) • sel (slope r) l t := by
  induction l using Multiset.induction_on generalizing j t with
  | empty =>
    rw [Multiset.card_zero] at hj
    rw [show j=0 by omega, show t=0 by omega,sel_zero,Nat.factorial_zero,mul_one,
      one_smul,forest_zero]; rfl
  | cons x l ih =>
    rw [Multiset.card_cons] at hj
    have h : ∀ z ∈ l, z.order = a := fun z hz => hl z (by simp [hz])
    rw [mix_cons (hl _ (by simp)) hr,mix_over h hr (by omega),mul_zero,zero_add]
    cases t with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        rw [zero_smul,zero_add,Nat.add_sub_cancel,ih h (by omega),smul_smul,sel_zero,
          sel_zero,Nat.factorial_succ,mul_assoc]
    | succ t =>
      rw [Nat.add_sub_cancel,ih h (by omega),sel_cons]
      cases j with
      | zero =>
        have e : sel (slope r) l (t+1) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          have haux (s : Multiset RTree) :
              ((s.map fun x => (1:R[X])+X*C (slope r x)).prod).natDegree ≤ s.card := by
            induction s using Multiset.induction_on with
            | empty => simp
            | cons z s hi =>
              rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
              have ht : (1+X*C (slope r z)).natDegree ≤ 1 :=
                natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))
              exact natDegree_mul_le.trans ((Nat.add_le_add ht hi).trans (by omega))
          exact (haux l).trans_lt (by omega)
        rw [zero_smul,add_zero,e,zero_add,Nat.factorial_succ]
        simp only [nsmul_eq_mul];push_cast;ring
      | succ j =>
        rw [Nat.add_sub_cancel,ih h (by omega),Nat.factorial_succ,Nat.factorial_succ]
        simp only [nsmul_eq_mul];push_cast;ring

end StanleyM3.M3
