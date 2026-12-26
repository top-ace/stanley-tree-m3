module
public import StanleyM3.Disjoint.Isolate

/-! A second, formal parameter indexes the convolution rows. Diagonal
series retain the power of the original cost variable in each row.
This makes a coefficient comparison valid at repeated marks as well. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open HFT.High (barR)
variable {a m s c k d r i j n e : ℕ} {l h u v : Multiset RTree}
variable {x y w z : RTree} {F G : Series}
namespace Conv

abbrev Rows := PowerSeries Series

def diag (F : Series) : Rows := PowerSeries.mk fun n => C (F.coeff n) * X^n

theorem diag_coeff (F : Series) (n : ℕ) :
    PowerSeries.coeff n (diag F) = C (F.coeff n)*X^n := PowerSeries.coeff_mk ..

theorem diag_mul (F G : Series) : diag (F*G) = diag F * diag G := by
  ext1 n
  rw [diag_coeff,coeff_mul,map_sum,sum_mul,PowerSeries.coeff_mul]
  refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
  have ht : i+j=n := mem_antidiagonal.mp hij
  rw [diag_coeff,diag_coeff,map_mul,← ht,pow_add]
  ring

def invRows (K : Rows) : Rows := K.invOfUnit 1

theorem inv_mul {K : Rows} (h : PowerSeries.coeff 0 K = 1) : invRows K * K = 1 :=
  PowerSeries.invOfUnit_mul _ _ (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,h];rfl)

theorem diag_unit (h : F.coeff 0 = 1) : PowerSeries.coeff 0 (diag F) = 1 := by
  rw [diag_coeff,h,map_one,pow_zero,mul_one]

def atZero : Rows →+* PowerSeries ℚ[X] := PowerSeries.map (evalRingHom 0)

theorem atZero_coeff (K : Rows) (n : ℕ) :
    PowerSeries.coeff n (atZero K) = (PowerSeries.coeff n K).coeff 0 := by
  rw [atZero,PowerSeries.coeff_map,coe_evalRingHom,coeff_zero_eq_eval_zero]

theorem atZero_diag (h : F.coeff 0 = 1) : atZero (diag F) = 1 := by
  ext1 n
  rw [atZero_coeff,diag_coeff,coeff_C_mul_X_pow,PowerSeries.coeff_one]
  split_ifs <;> first | rfl | (subst n; exact h) | omega

theorem atZero_inv (h : F.coeff 0 = 1) : atZero (invRows (diag F)) = 1 := by
  have he := congrArg atZero (inv_mul (diag_unit h))
  rwa [map_mul,atZero_diag h,mul_one,map_one] at he

/-- The root component is restored after a path edge has been crossed. -/
def repair (j : ℕ) (F : Series) := F + C (X * F.eval 1) * X^j

theorem repair_add (j : ℕ) (F G : Series) :
    repair j (F+G) = repair j F + repair j G := by
  rw [repair,repair,repair,eval_add,mul_add,map_add]; ring

theorem repair_sub (j : ℕ) (F G : Series) :
    repair j (F-G) = repair j F - repair j G := by
  rw [repair,repair,repair,eval_sub,mul_sub,map_sub]; ring

theorem repair_sum (t : Finset ℕ) (f : ℕ → Series) (j : ℕ) :
    repair j (∑ i ∈ t, f i) = ∑ i ∈ t, repair j (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [repair]
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,repair_add,ih]

theorem repair_origin (hj : 0 < j) (F : Series) : (repair j F).coeff 0 = F.coeff 0 := by
  rw [repair,coeff_add,coeff_C_mul_X_pow,ite_eq_right hj.ne,add_zero]

theorem repair_diag (F G : Series) (hq : i ≤ j) :
    repair j (F * PowerSeries.coeff i (diag G)) =
      repair (j-i) F * PowerSeries.coeff i (diag G) := by
  rw [diag_coeff,repair,repair,eval_mul,eval_mul,eval_pow,eval_X,one_pow,mul_one,eval_C,
    map_mul,map_mul,map_mul,show (X:Series)^j = X^(j-i)*X^i from
      by rw [← pow_add,Nat.sub_add_cancel hq]]
  ring

theorem geom_eval (F : R) : (geom F).eval 1 = barR F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [geom,wt,barR,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg => rw [map_add,eval_add,hf,hg,map_add]
  | mul_X F i hf => rw [map_mul,geom_p,eval_mul,hf,map_mul,HFT.High.bar_p,eval_mul,
      eval_C,eval_pow,eval_X,one_pow,mul_one]

theorem geom_restore {F : R} (h : (wt F).natDegree < j) :
    geom F + geom (complete j F) = repair j (geom F) := by
  have hj : (geom F).natDegree < j := natDegree_map_le.trans_lt h
  rw [repair,geo_complete,eval_eq_sum_range' hj]
  simp

theorem mark_frame (hw : w.order < x.order-j) (hj : j < x.order) :
    markAt (link w x) (w.order+j) =
      PowerSeries.coeff (w.order+j) (diag (geom (link w x).P)) +
      repair (w.order+j) (geom w.P * markAt x j) := by
  have hn := order_link w x
  have hz := Connected.pderiv_of_degree (w.P_degree.trans hw)
  have hp : pderiv (x.order-j) (link w x).P = w.P * pderiv (x.order-j) x.Q := by
    rw [P_link,pderiv_mul,hz,zero_mul,zero_add]
  have hd := pd_bound (Nat.le_sub_one_of_lt (link w x).P_degree) (x.order-j)
  have he := geom_restore (hd.trans_lt (show _ < w.order+j by have := w.order_pos; omega))
  rw [hp,map_mul] at he
  rw [markAt,E,Connected.pderiv_Q _ (by omega),hn,Nat.add_sub_add_left,hp,map_add,map_add,
    map_mul,geom_layer,diag_coeff,add_assoc,he]
  rfl

end Conv
end StanleyM3.Disjoint
