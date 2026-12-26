module
public import StanleyM3.M3.MatchedSums
public import StanleyM3.Path.Counts
@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv constantCoeff pderiv_mul pderiv_X_self pderiv_X_of_ne)
open HFT (cut cut_p)
open Centroid (coeff_Q descendants)
open StanleyM3.Path (number)

theorem deriv_cut (F : R) (hr : 0 < r) (ha : r ≤ a) :
    pderiv r (cut a F) = cut a (pderiv r F) := by
  induction F using MvPolynomial.induction_on with
  | C x => simp [cut]
  | add F G h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X F i ih =>
    rw [map_mul,pderiv_mul,ih,pderiv_mul,map_add,map_mul,map_mul]
    by_cases e : i = r
    · subst i; rw [cut_p hr ha,pderiv_X_self,map_one]
    rw [pderiv_X_of_ne e,map_zero]
    by_cases h : 1 ≤ i ∧ i ≤ a
    · rw [cut_p h.1 h.2,pderiv_X_of_ne e]
    rw [show cut a (p i) = 0 by simp [cut,p,h],map_zero]

theorem cut_zero (F : R) (a : ℕ) :
    layer (cut a F) 0 = MvPolynomial.C (constantCoeff F) := by
  induction F using MvPolynomial.induction_on with
  | C x => simp [cut,layer,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G h g => rw [map_add,Connected.layer_add,h,g,map_add,map_add]
  | mul_X F i _ =>
    rw [map_mul,map_mul MvPolynomial.constantCoeff,MvPolynomial.constantCoeff_X,mul_zero,map_zero]
    by_cases h : 1 ≤ i ∧ i ≤ a
    · rw [cut_p h.1 h.2,layer_mul_p,ite_eq_right (by omega)]
    rw [show cut a (p i) = 0 by simp [cut,p,h],mul_zero]
    simp [layer]

theorem slope_zero (hx : x.order = a) (hr : 0 < r) (ha : r < a) :
    layer (slope r x) 0 = (number x r : R) := by
  have h : cut a x.Q = x.Q := by
    rw [Q_eq,map_add,HFT.cut_P x hx.le,U,HFT.cut_complete (HFT.cut_P x hx.le) hx.le]
  have e := deriv_cut x.Q hr ha.le
  rw [h] at e
  rw [slope,e,cut_zero,Centroid.single_deriv,coeff_Q,Multiset.map_cons,Multiset.count_cons]
  simp [hx,ha.ne,Path.number,Path.countOrder]

theorem slope_bit (hx : x.order = a) (hr : a < 2*r) (ha : r < a) :
    layer (slope r x ^ 2 - slope r x) 0 = 0 := by
  have h := slope_zero hx (by omega) ha
  have hle : number x r ≤ 1 := Path.at_most_one (by omega)
  rw [sq,layer,map_sub,coeff_sub]
  change layer (slope r x * slope r x) 0 - layer (slope r x) 0 = 0
  rw [product_at _ (fun _ hi => (Nat.not_lt_zero _ hi).elim),h]
  rcases (show number x r = 0 ∨ number x r = 1 by omega) with h|h <;> simp [h]

end StanleyM3.M3
