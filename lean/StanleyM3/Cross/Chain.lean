module
public import StanleyM3.Cross.EdgeJet

/-! Differentiation along a genuine root. Moving the root contributes
only lower derivatives, whose free precision is strictly better. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


open Pairing (CostLow)

theorem neg_at {Y : R[X]} (hh : At Y w A) : At (-Y) w (-A) :=
  ⟨dvd_neg.mpr hh.dvd,by rw [coeff_neg,hh.coeff]⟩

theorem unshift_at {Y : R[X]} (hh : At (X^g*Y) w A) (hw : g ≤ w) : At Y (w-g) A := by
  have hd := hh.dvd
  rw [← Nat.add_sub_of_le hw,pow_add] at hd
  exact ⟨(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hd,by
    simpa only [coeff_X_pow_mul',ite_eq_left hw] using hh.coeff⟩

theorem RatioJet.neg (h : RatioJet a k g r A B F w n) :
    RatioJet a k g r A B (-F) w n := by
  obtain ⟨u,v,z,hu,hv,hz,h₁,h₂⟩ := h
  refine ⟨-u,-v,-z,?_,?_,?_,by rw [mul_neg,h₁,mul_neg],by rw [mul_neg,h₂,mul_neg]⟩
  · simpa only [series,map_neg] using neg_at hu
  · rw [jet1,paid,series,map_neg,map_neg];rw [show ∀ P Q : R[X], P * -Q = -(P*Q) from fun _ _ => by ring];exact neg_at hv
  rw [jet2,paid,series,map_neg,map_neg,map_neg];rw [show ∀ P Q : R[X], P * -Q = -(P*Q) from fun _ _ => by ring];exact neg_at hz

theorem subst_rule (hr : r ≠ a) (A F : R) :
    pderiv r (subst a A F) =
      subst a A (pderiv r F) + pderiv r A * subst a A (pderiv a F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add F G h g => simp only [map_add,h,g];ring
  | mul_X F i h =>
    rw [map_mul,pderiv_mul,h,pderiv_mul,pderiv_mul (i:=a)]
    by_cases e : i=a
    · subst i
      rw [subst_at,pderiv_X_self,pderiv_X_of_ne hr.symm]
      simp only [map_mul,map_add,map_one,map_zero,subst_at]
      ring
    rw [subst_ne _ e,pderiv_X_of_ne e]
    by_cases e' : i=r
    · subst i
      simp only [pderiv_X_self,map_mul,map_add,map_one,map_zero,subst_ne _ e]
      ring
    simp only [pderiv_X_of_ne e',map_mul,map_add,map_zero,subst_ne _ e]
    ring

include q

theorem Edge.response (ht : t ≠ b) :
    RatioJet a k g (a-j) (p (a-k)*fixedR a k H x b t) (fixedS a j H g x b t)
      (subst a (-tailQ (x b)) (core l h)) w (m-1) := by
  have hh := jet_product (S:=univ) (d:=fun i => rank k (x b) (y i))
    (j:=fun i => if i=b then 0 else 1) (fun i _ => q.factor_response ht i)
  have he : ∑ i : Fin m,(if i=b then 0 else 1 : ℕ)=m-1 := by
    rw [← sum_erase_add _ _ (mem_univ b),sum_congr rfl (g:=fun _ => 1)
      (fun i hi => ite_eq_right (mem_erase.mp hi).1)]
    simp
  rw [row_weight q.toMixed q.paired q.account' b,he] at hh
  rw [core,map_sub,true_root (q.paired.mem_left b) (q.left_order b),zero_sub,
    other_product q.right,← q.paired.right,Multiset.map_map]
  exact hh.neg

theorem Edge.twog : g+g ≤ w := by
  have h₁ := q.roomy
  have h₂ := Nat.mul_le_mul_right k q.three
  have h₃ := q.reduce.trans q.hlt
  omega

end StanleyM3.Cross
