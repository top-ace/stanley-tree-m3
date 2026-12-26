module
public import StanleyM3.M3.BookCost

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {d : ℕ → ℕ} {w ε η : ℕ}

theorem Free.fixed_origin (hd : Free a k d) (ε : ℕ) :
    cost d (M3.origin a k ε) = C (M3.origin a k ε) := by
  simp [M3.origin,cost_p,hd.z]

theorem origin_zero (hk : k < a) (ε : ℕ) : layer (origin a k ε) 0 = 1 := by
  rw [origin,Connected.layer_add,layer_mul_p,ite_eq_right (by omega)]
  simp [layer]

theorem part_subst (hx : d a = 0) (hA : cost d A = C A) (F : R) (w : ℕ) :
    part d w (subst a A F) = subst a A (part d w F) := by
  induction F using MvPolynomial.induction_on generalizing w with
  | C t => cases w <;> simp [part,subst,cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G h g =>
    unfold part at *
    rw [map_add,map_add,coeff_add,h,g,map_add (cost d),coeff_add,map_add]
  | mul_X F i ih =>
    rw [map_mul,part,part,Pairing.cost_mul_p]
    by_cases e : i=a
    · subst i
      rw [subst_at,hx,ite_eq_left (by omega),Nat.sub_zero,map_mul,hA,coeff_mul_C,
        map_mul,subst_at]
      exact congrArg (· * A) (ih w)
    rw [subst_ne _ e,Pairing.cost_mul_p]
    split
    · rw [map_mul,subst_ne _ e]
      exact congrArg (· * p i) (ih _)
    rw [map_zero]

theorem part_evaluation (hx : d a = 0) (hA : cost d A = C A) (F : R) (w : ℕ) :
    (((mark a F).map (cost d).toRingHom).eval (C A)).coeff w = subst a A (part d w F) := by
  rw [← hA,cost_at_mark,← part_subst hx hA]
  rfl

theorem mark_part (hx : d a = 0) (F : R) (w j : ℕ) :
    (mark a (part d w F)).coeff j = part d w ((mark a F).coeff j) := by
  induction F using MvPolynomial.induction_on generalizing w j with
  | C t => cases w <;> cases j <;> simp [part,mark,cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G h g =>
    unfold part at *
    rw [map_add,coeff_add,map_add,coeff_add,h,g,map_add (mark a),coeff_add,map_add,coeff_add]
  | mul_X F i ih =>
    rw [part,Pairing.cost_mul_p,map_mul (mark a)]
    by_cases e : i=a
    · subst i
      rw [hx,ite_eq_left (by omega),Nat.sub_zero,map_mul,mark_self]
      cases j with
      | zero => rw [coeff_mul_X_zero,coeff_mul_X_zero];simp [part]
      | succ j => rw [coeff_mul_X,coeff_mul_X];exact ih _ _
    rw [mark_ne e,coeff_mul_C,part,Pairing.cost_mul_p]
    split
    · rw [map_mul,mark_ne e,coeff_mul_C]
      exact congrArg (· * p i) (ih _ _)
    rw [map_zero,coeff_zero]

theorem mark_inj (a : ℕ) (F : R) (h : mark a F = 0) : F = 0 := by
  simpa [show subst a (p a) = AlgHom.id ℚ R by
    apply MvPolynomial.algHom_ext; intro i
    by_cases hi : i = a
    · subst i; exact subst_at .. 
    exact subst_ne _ hi] using (mark_eval (a:=a) F (p a)).symm.trans (by rw [h,eval_zero])

theorem cost_fit (hx : d a = 0) (F : R) :
    X^w ∣ cost d F ↔ ∀ j, X^w ∣ cost d ((mark a F).coeff j) := by
  constructor
  · intro h j
    apply X_pow_dvd_iff.mpr
    intro i hi
    change part _ _ _ = 0
    rw [← mark_part hx,show part d i F = 0 from X_pow_dvd_iff.mp h i hi,map_zero,coeff_zero]
  intro h
  rw [← cost_full (cost d) a F]
  exact dvd_eval (fun j => by rw [coeff_map];exact h j) _

end StanleyM3.M3
