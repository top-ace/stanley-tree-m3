module
public import StanleyM3.Shared.IntegerRows

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S T : Type} [CommRing S] [CommRing T]

def lin (g f : RTree → S) (l : Multiset RTree) : S[X] :=
  (l.map fun z => C (g z)+X*C (f z)).prod

theorem lin_cons (g f : RTree → S) (x : RTree) (l : Multiset RTree) :
    lin g f (x ::ₘ l) = (C (g x)+X*C (f x)) * lin g f l := by simp [lin]

theorem lin_zero (g f : RTree → S) (l : Multiset RTree) :
    (lin g f l).coeff 0 = (l.map g).prod := by
  induction l using Multiset.induction_on with
  | empty => simp [lin]
  | cons x l ih =>
    rw [lin_cons,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_X_mul_zero,
      ih,add_zero,Multiset.map_cons,Multiset.prod_cons]

theorem lin_step (g f : RTree → S) (x : RTree) (l : Multiset RTree) (i : ℕ) :
    (lin g f (x ::ₘ l)).coeff (i+1) =
      g x*(lin g f l).coeff (i+1) + f x*(lin g f l).coeff i := by
  rw [lin_cons,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_X_mul,coeff_C_mul]

theorem lin_map (g f : RTree → S) (l : Multiset RTree) (σ : S →+* T) :
    (lin g f l).map σ = lin (σ ∘ g) (σ ∘ f) l := by
  induction l using Multiset.induction_on with
  | empty => simp [lin]
  | cons x l ih =>
    rw [lin_cons,lin_cons,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,
      Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,ih]
    rfl

theorem lin_scale {f f' : RTree → S} {G H : S} (g : RTree → S)
    (h : ∀ x ∈ l, G * f x = H * f' x) (j : ℕ) :
    G^j*(lin g f l).coeff j = H^j*(lin g f' l).coeff j := by
  induction l using Multiset.induction_on generalizing j with
  | empty =>
    cases j <;> simp only [lin,Multiset.map_zero,Multiset.prod_zero,coeff_one] <;> simp
  | cons x l ih =>
    have hh := ih (fun z hz => h z (by simp [hz]))
    cases j with
    | zero => rw [pow_zero,pow_zero,lin_zero,lin_zero]
    | succ j =>
      rw [lin_step,lin_step,mul_add,mul_add,mul_left_comm _ (g x),hh,mul_left_comm (H^_) (g x)]
      congr 1
      rw [pow_succ,pow_succ]
      linear_combination G^j * (lin g f l).coeff j * h x (by simp) +
        (H*f' x) * hh j

theorem lin_top (g f : RTree → S) (l : Multiset RTree) :
    (lin g f l).coeff l.card = (l.map f).prod := by
  induction l using Multiset.induction_on with
  | empty => simp [lin]
  | cons x l ih =>
    rw [Multiset.card_cons,lin_step,ih,Multiset.map_cons,Multiset.prod_cons]
    have e : (lin g f l).natDegree ≤ l.card := by
      clear ih
      induction l using Multiset.induction_on with
      | empty => simp [lin]
      | cons z l h =>
        rw [lin_cons,Multiset.card_cons,Nat.add_comm]
        exact natDegree_mul_le.trans (Nat.add_le_add
          (natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by rw [natDegree_C,add_zero]; exact natDegree_X_le))) h)
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le e),mul_zero,zero_add]

theorem lin_eval (g f : RTree → S) (l : Multiset RTree) (A : S) :
    (lin g f l).eval A = (l.map fun x => g x+A*f x).prod := by
  induction l using Multiset.induction_on with
  | empty => simp [lin]
  | cons x l ih =>
    rw [lin_cons,eval_mul,eval_add,eval_C,eval_mul,eval_X,eval_C,ih,
      Multiset.map_cons,Multiset.prod_cons]

open scoped Classical
theorem lin_bound (g f : RTree → S) (l : Multiset RTree) :
    (lin g f l).natDegree ≤ (l.filter (fun x => f x ≠ 0)).card := by
  induction l using Multiset.induction_on with
  | empty => simp [lin]
  | cons x l ih =>
    rw [lin_cons,Multiset.filter_cons]
    by_cases e : f x = 0
    · rw [ite_eq_right (not_not.mpr e),e,map_zero,mul_zero,add_zero,zero_add]
      exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact ih)
    rw [ite_eq_left e,Multiset.card_add,Multiset.card_singleton]
    exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by rw [natDegree_C,add_zero]; exact natDegree_X_le))) ih)

end StanleyM3.Shared
