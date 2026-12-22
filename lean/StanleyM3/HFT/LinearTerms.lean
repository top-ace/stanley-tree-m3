module
public import StanleyM3.HFT.Unbalanced
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

/-- Collapse all labels to the same indeterminate, keeping the tree
variable T as the coefficient-ring indeterminate. -/
def barR : R →+* ℚ[X] := MvPolynomial.eval₂Hom C (fun _ => X)
def aug : R →+* ℚ := (evalRingHom 0).comp barR
def jet : R[X] →+* ℚ[X][X] := eval₂RingHom ((mapRingHom C).comp barR) (C X)
def lin (P : R[X]) : ℚ[X] := (jet P).coeff 1

@[simp] theorem bar_p (n : ℕ) : barR (p n) = X := MvPolynomial.eval₂Hom_X' _ _ _
@[simp] theorem aug_p (n : ℕ) : aug (p n) = 0 := by simp [aug]

theorem aug_cut (j : ℕ) (a : R) : aug (cut j a) = aug a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [cut]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | mul_X a i _ =>
    rw [map_mul,map_mul,map_mul,aug_p,mul_zero]
    by_cases hi : 1 ≤ i ∧ i ≤ j
    · rw [cut_p hi.1 hi.2,aug_p,mul_zero]
    · simp [cut,p,hi]

theorem jet_C (a : R) : jet (C a) = (barR a).map C := eval₂_C _ _
theorem jet_X : jet X = C X := eval₂_X _ _

theorem jet_zero (P : R[X]) : (jet P).coeff 0 = P.map aug := by
  rw [coeff_zero_eq_eval_zero]
  have e : (evalRingHom 0).comp jet = mapRingHom aug := by
    apply Polynomial.ringHom_ext
    · intro a
      change eval 0 (jet (C a)) = (C a).map aug
      rw [jet_C,eval_map,Polynomial.map_C]
      simpa [aug] using (eval₂_at_apply (p := barR a) (C : ℚ →+* ℚ[X]) 0)
    · change eval 0 (jet X) = X.map aug
      rw [jet_X,eval_C,Polynomial.map_X]
  exact DFunLike.congr_fun e P

@[simp] theorem lin_add (P Q : R[X]) : lin (P+Q) = lin P + lin Q := by
  rw [lin,map_add,coeff_add]; rfl

@[simp] theorem lin_sub (P Q : R[X]) : lin (P-Q) = lin P - lin Q := by
  rw [lin,map_sub,coeff_sub]; rfl

@[simp] theorem lin_X : lin X = 0 := by simp [lin,jet_X]
@[simp] theorem lin_one : lin 1 = 0 := by rw [lin,map_one jet,coeff_one]; simp
@[simp] theorem lin_zero : lin 0 = 0 := by simp [lin]
@[simp] theorem lin_C (a : R) : lin (C a) = C ((barR a).coeff 1) := by
  rw [lin,jet_C,coeff_map]

theorem lin_mul (P Q : R[X]) : lin (P*Q) = P.map aug * lin Q + lin P * Q.map aug := by
  rw [lin,map_mul,coeff_mul]
  simp [Finset.Nat.antidiagonal_succ,jet_zero,lin]

theorem coeff_lin (P : R[X]) (i : ℕ) : (lin P).coeff i = (barR (P.coeff i)).coeff 1 := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => rw [lin_add,coeff_add,coeff_add,map_add,coeff_add,ha,hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,lin,map_mul,jet_C,map_pow,jet_X,← map_pow,coeff_mul_C,
      coeff_map,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp

theorem degree_lin (P : R[X]) : (lin P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_lin,coeff_eq_zero_of_natDegree_lt hi,map_zero,coeff_zero]

theorem aug_U (x : RTree) : aug x.U = 0 := by
  rw [completion_sum x le_rfl,map_sum]
  simp

theorem aug_D (x : RTree) : x.D.map aug = X^x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [D_eq,Polynomial.map_add,Polynomial.map_C,aug_U,map_zero,add_zero,L_eq,
      children_node,Polynomial.map_mul,Polynomial.map_X,order_node,pow_succ',Polynomial.map_multiset_prod]
    congr 1
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons y s h =>
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,total_cons,pow_add,
        ih y (by simp),h (fun z hz => ih z (Multiset.mem_cons_of_mem hz))]

theorem aug_L (x : RTree) : x.L.map aug = X^x.order := by
  have h := aug_D x
  rwa [D_eq,Polynomial.map_add,Polynomial.map_C,aug_U,map_zero,add_zero] at h


theorem bar_zero (a : R) : (barR a).coeff 0 = aug a := coeff_zero_eq_eval_zero _

theorem linear_U (x : RTree) : (barR x.U).coeff 1 = 1 := by
  rw [completion_sum x le_rfl,map_sum,finsetSum_coeff]
  have hx := x.order_pos
  rw [Finset.sum_eq_single_of_mem x.order (Finset.mem_Ico.mpr ⟨hx,Nat.lt_succ_self _⟩)]
  · rw [map_mul,bar_p,coeff_X_mul,bar_zero,← coeff_map aug,aug_L,coeff_X_pow_self]
  · intro i _ hne
    rw [map_mul,bar_p,coeff_X_mul]
    rw [bar_zero]
    rw [← coeff_map aug,aug_L,coeff_X_pow,ite_eq_right hne]

theorem linear_cut_U (x : RTree) (hn : n < x.order) :
    (barR (cut n x.U)).coeff 1 = 0 := by
  rw [completion_sum x le_rfl,map_sum,map_sum,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_mul,map_mul]
  by_cases h : i ≤ n
  · rw [cut_p (Finset.mem_Ico.mp hi).1 h,bar_p,coeff_X_mul]
    rw [bar_zero]
    rw [aug_cut,← coeff_map aug,aug_L,coeff_X_pow,ite_eq_right (by omega)]
  · rw [show cut n (p i) = 0 by simp [cut,p,h],map_zero,zero_mul,coeff_zero]

theorem linear_D (x : RTree) : (lin x.D).eval 1 = (x.order : ℚ) := by
  induction x using RTree.induction with
  | h s ih =>
    rw [D_eq,lin_add,lin_C,linear_U,L_eq,children_node,lin_mul,lin_X,Polynomial.map_X]
    simp only [zero_mul,add_zero,eval_add,eval_mul,eval_X,one_mul,eval_C,order_node,Nat.cast_add,
      Nat.cast_one,add_left_inj]
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons y s hs =>
      have hu : (s.map D).prod.map aug = X ^ total s := by
        have := aug_L (node s)
        rw [L_eq,children_node,order_node,pow_succ',Polynomial.map_mul,Polynomial.map_X] at this
        exact mul_left_cancel₀ X_ne_zero this
      rw [Multiset.map_cons,Multiset.prod_cons,lin_mul,aug_D,hu,eval_add,eval_mul,eval_mul,
        ih y (by simp),hs (fun z hz => ih z (Multiset.mem_cons_of_mem hz)),total_cons]
      simp [add_comm]

theorem linear_L (x : RTree) : (lin x.L).eval 1 + 1 = (x.order : ℚ) := by
  have := linear_D x
  rwa [D_eq,lin_add,lin_C,linear_U,eval_add,eval_C] at this


theorem aug_forest (s : Multiset RTree) : (s.map D).prod.map aug = X ^ total s := by
  have e := aug_L (node s)
  rw [L_eq,children_node,order_node,pow_succ',Polynomial.map_mul,Polynomial.map_X] at e
  exact mul_left_cancel₀ X_ne_zero e

theorem linear_forest (s : Multiset RTree) (hs : ∀ z ∈ s, z.order < j)
    (i : ℕ) (hi : i+j ≤ total s) : (lin (s.map D).prod).coeff i = 0 := by
  induction s using Multiset.induction_on generalizing i with
  | empty => simp
  | @cons y s ih =>
    have := hs y (by simp)
    rw [total_cons] at hi
    rw [Multiset.map_cons,Multiset.prod_cons,lin_mul,aug_D,aug_forest,coeff_add,
      coeff_X_pow_mul',coeff_mul_X_pow',ite_eq_right (show ¬ total s ≤ i by omega),add_zero]
    split
    · exact ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz)) _ (by omega)
    · rfl

theorem linear_core_low (hs : Short (j-1) x) (hj : 0 < j)
    (i : ℕ) (hi : i+j ≤ x.order) : (lin x.L).coeff i = 0 := by
  rw [L_eq,lin_mul,lin_X,zero_mul,add_zero,Polynomial.map_X]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul]
    have he := order_node x.children
    rw [node_children] at he
    exact linear_forest (j := j) _ (fun z hz => by have := hs z hz; omega) i (by omega)

theorem linear_A (hj : j ≤ x.order) :
    lin (A j x) = lin (core j x) := by
  rw [A,D_eq,Polynomial.map_add,Polynomial.map_C,lin_add,lin_C]
  have := x.order_pos
  rw [show (cut (j-1)).toRingHom x.U = cut (j-1) x.U from rfl,linear_cut_U x (by omega),
    map_zero,add_zero]
  rfl

theorem linear_missing (hs : Short j x) (hm : Missing j x) (hj : j ≤ x.order) :
    lin (A j x) = lin x.L := by
  rw [linear_A hj,core,cut_core (short_missing hs hm)]

theorem linear_present (h : WithChild j y z v) (hb : y.order < 2*j) :
    lin (A j y) = X^v.order * lin z.L + lin v.L * X^j := by
  have ho := upper_order h
  have e : core j y = v.L * A j z := by
    rw [core,L_eq,h.2,Multiset.map_cons,Multiset.prod_cons,
      show X * (z.D * (v.children.map D).prod) = v.L * z.D by rw [L_eq]; ring,
      Polynomial.map_mul,cut_core (fun w hw => by have := child_lt hw; omega)]
    rfl
  have ez : Short (j-1) z := fun w hw => Nat.le_sub_one_of_lt ((child_lt hw).trans_eq h.1)
  have hz : (A j z).map aug = X^j := by
    rw [A,Polynomial.map_map,show aug.comp (cut (j-1)).toRingHom = aug from
      RingHom.ext (aug_cut _),aug_D,h.1]
  rw [linear_A (by omega),e,lin_mul,aug_L,hz,linear_A h.1.ge,core,cut_core ez]

/-- The two linear counts differ by one. No term contributing to this
difference has tree degree at most d = r-j. -/
theorem linear_gap (hs : Short j x) (hm : Missing j x) (hx : x.order = r)
    (hy : y.order = r) (h : WithChild j y z v) (hb : r < 2*j) :
    (lin (A j x - A j y)).eval 1 = 1 ∧
    ∀ i ≤ r-j, (lin (A j x - A j y)).coeff i = 0 := by
  have ho := upper_order h
  have hv := v.order_pos
  rw [lin_sub,linear_missing hs hm (by omega),linear_present h (by omega)]
  constructor
  · simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_X,one_pow,mul_one,one_mul]
    have he : x.order = v.order + z.order := by rw [h.1]; omega
    have ha := linear_L x
    rw [he,Nat.cast_add] at ha
    linarith [linear_L z,linear_L v]
  · intro i hi
    rw [coeff_sub,linear_core_low (short_missing hs hm) (by omega) _ (by omega),coeff_add,
      coeff_X_pow_mul',coeff_mul_X_pow',ite_eq_right (show ¬ j ≤ i by omega),add_zero]
    split
    · rw [show i-v.order = 0 by omega,L_eq,lin_mul,lin_X,Polynomial.map_X]
      simp
    · simp

end StanleyM3.HFT.High
