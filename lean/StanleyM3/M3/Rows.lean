module
public import StanleyM3.M3.Mark

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

def tailQ (x : RTree) : R := x.Q - p x.order

theorem tail_low (x : RTree) : Below x.order (tailQ x) := by
  obtain ⟨A,h,e⟩ := x.Q_monic_linear
  rwa [tailQ,e,add_sub_cancel_left]

theorem marked_Q (h : x.order = a) : mark a x.Q = X + C (tailQ x) := by
  subst a
  have e := mark_low (tail_low x)
  rw [tailQ,map_sub,mark_self] at e
  rw [tailQ,← e,add_comm,sub_add_cancel]

theorem tail_prefix (h : x.order = a) : Agree a (tailQ x) x.P := by
  subst a
  intro i hi
  rw [tailQ,layer,map_sub,wt_Q,wt_p,coeff_sub,coeff_add,coeff_mul_X_pow',
    coeff_mul_X_pow',ite_eq_right hi.not_ge,ite_eq_right hi.not_ge,sub_zero,add_zero]
  rfl

theorem tail_start (x : RTree) : Starts 0 (tailQ x) :=
  starts_zero.mpr (by rw [tail_prefix (x:=x) rfl _ x.order_pos,P_zero]; exact one_ne_zero)

theorem marked_forest_deg (ha : ∀ x ∈ l, x.order = a) :
    (mark a (forest l)).natDegree ≤ l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    rw [forest_cons,map_mul,marked_Q (ha _ (by simp)),Multiset.card_cons]
    apply natDegree_mul_le.trans
    have h := ih (fun y hy => ha y (by simp [hy]))
    have : (X + C (tailQ x)).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    omega

theorem marked_top (ha : ∀ x ∈ l, x.order = a) :
    (mark a (forest l)).coeff l.card = 1 := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    have hb : ∀ y ∈ l, y.order = a := fun y hy => ha y (by simp [hy])
    rw [forest_cons,map_mul,marked_Q (ha _ (by simp)),Multiset.card_cons,add_mul,
      coeff_add,coeff_X_mul,coeff_C_mul,ih hb,coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (marked_forest_deg hb)),mul_zero,add_zero]

theorem marked_second (ha : ∀ x ∈ l, x.order = a) (hp : 0 < l.card) :
    (mark a (forest l)).coeff (l.card-1) = (l.map tailQ).sum := by
  induction l using Multiset.induction_on with
  | empty => simp at hp
  | @cons x l ih =>
    have hb : ∀ y ∈ l, y.order = a := fun y hy => ha y (by simp [hy])
    rw [forest_cons,map_mul,marked_Q (ha _ (by simp)),Multiset.card_cons,
      Nat.add_sub_cancel,add_mul,coeff_add,coeff_C_mul,marked_top hb,mul_one,
      Multiset.map_cons,Multiset.sum_cons,add_comm]
    by_cases h : l = 0
    · subst l; simp
    have he := Multiset.card_pos.mpr h
    rw [← ih hb he]
    congr 1
    exact (congrArg (fun i => (X * mark a (forest l)).coeff i)
      (show l.card = l.card-1+1 by omega)).trans (coeff_X_mul ..)

theorem sum_tail_prefix (ha : ∀ x ∈ l, x.order = a) :
    Agree a (l.map tailQ).sum (l.map P).sum := by
  induction l using Multiset.induction_on with
  | empty => exact Agree.refl _ _
  | @cons x l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (tail_prefix (ha _ (by simp))).add (ih fun y hy => ha y (by simp [hy]))

theorem sum_P_degree (ha : ∀ x ∈ l, x.order = a) (hp : 0 < a) :
    (wt (l.map P).sum).natDegree < a := by
  induction l using Multiset.induction_on with
  | empty => simpa
  | @cons x l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,map_add]
    apply natDegree_add_le _ _ |>.trans_lt
    exact max_lt_iff.mpr ⟨x.P_degree.trans_eq (ha _ (by simp)),ih fun y hy => ha y (by simp [hy])⟩

theorem sum_tail_constant (ha : ∀ x ∈ l, x.order = a) :
    layer (l.map tailQ).sum 0 = (l.card : R) := by
  induction l using Multiset.induction_on with
  | empty => simp [layer]
  | @cons x l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
      show layer (tailQ x + (l.map tailQ).sum) 0 = layer (tailQ x) 0 + layer (l.map tailQ).sum 0 by simp [layer],
      ih (fun y hy => ha y (by simp [hy])),tail_prefix (x:=x) rfl _ x.order_pos,P_zero,add_comm]

theorem marked_product (ha : ∀ x ∈ u, x.order < a) (l : Multiset RTree) (i : ℕ) :
    (mark a (forest l * forest u)).coeff i = (mark a (forest l)).coeff i * forest u := by
  rw [map_mul,mark_low (HFT.forest_low ha),coeff_mul_C]

end StanleyM3.M3
