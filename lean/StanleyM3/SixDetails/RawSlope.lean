module
public import StanleyM3.Cross.FirstWrong

/-! Keep the original independent marks.  Give every non-root
variable cost at most k.  A derivative now loses at most k even
when the marked variable can occur more than once in a branch. -/
@[expose] public section
noncomputable section
namespace StanleyM3.SixDetails
open Polynomial Finset RTree M3 StanleyM3.Path
open Cross (Opening Mismatch underneath)
open Pairing (CostLow)
open MvPolynomial (pderiv)
open scoped Classical
variable {a m s c k w H d e δ n r : ℕ} {l h u v : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {F : R}


def cap (a k i : ℕ) := if i=a then 0 else min k i

theorem cap_le (a k i : ℕ) : cap a k i ≤ i := by
  unfold cap;split <;> omega

theorem capped (hl : Agree k F 0) (ht : pderiv a F=0) : CostLow (cap a k) k F := by
  apply CostLow.of_partials hl
  intro i hi
  by_cases h : i=a
  · subst i
    rw [ht,CostLow,map_zero];exact dvd_zero _
  rw [cap,ite_eq_right h] at hi ⊢
  rw [show k-min k i=0 by omega,CostLow,pow_zero]
  exact one_dvd _

def differentiate (I : List ℕ) (F : R) := I.foldl (fun G i => pderiv i G) F

theorem derivative_cost (hh : CostLow (cap a k) n F) (I : List ℕ) :
    CostLow (cap a k) (n-I.length*k) (differentiate I F) := by
  induction I generalizing F n with
  | nil => simpa [differentiate] using hh
  | cons i I ih =>
    have hi : cap a k i≤k := by unfold cap;split <;> omega
    rw [List.length_cons,Nat.succ_mul]
    exact (ih (hh.pd i)).mono (by omega)

variable (q : Opening a m s c k w H l h u v x y)
include q

theorem capped_forest : CostLow (cap a k) (m*k) (core l h) := by
  apply Cross.power_precision q.toPair (by simp [cap])
  intro z hz t ht
  have hv : Agree k (tailQ t) (tailQ z) :=
    ((tail_prefix (q.right _ ht)).mono (by have := q.half;omega)).trans
      ((q.failure.prefix.cross hz ht).symm.trans
        ((tail_prefix (q.left _ hz)).symm.mono (by have := q.half;omega)))
  apply capped (agree_sub.mpr hv)
  rw [map_sub,Pairing.tail_no_top (q.right _ ht),Pairing.tail_no_top (q.left _ hz),sub_zero]

theorem derivative_forest (I : List ℕ) :
    Agree ((m-I.length)*k) (differentiate I (core l h)) 0 := by
  rw [Nat.sub_mul]
  exact (derivative_cost (capped_forest q) I).original (cap_le a k)

theorem raw_slope_sum (hr : a-r < (m-1)*k) :
    (∑ i, (slope r (x i)-slope r (y i)))=0 := by
  have hm := q.three
  have hp := Cross.power_cost q.toPair q.paired (by simp [cap])
    (capped_forest q) 0 (by omega : 1<m)
  have hv : CostLow (cap a k) (m*k) ((∑ i,(y i).Q)-∑ i,(x i).Q) := by
    simpa only [Cross.sumDiff,Cross.centered,zero_sub,pow_one,sum_neg_distrib,neg_sub_neg] using hp
  have he := (hv.pd r).original (cap_le a k)
  rw [map_sub,map_sum,map_sum,agree_sub] at he
  have hb : a-r < m*k-cap a k r := by
    rw [Nat.sub_mul,one_mul] at hr
    unfold cap;split <;> omega
  have hd (z : Fin m → RTree) (hz : ∀ i,(z i).order=a) :
      (wt (∑ i,pderiv r (z i).Q)).natDegree < m*k-cap a k r := by
    rw [map_sum]
    exact (natDegree_sum_le_of_forall_le _ _ (fun i _ => slope_bound (hz i) r)).trans_lt hb
  rw [sum_sub_distrib,sub_eq_zero]
  exact (he.eq_of_bound (hd y q.right_order) (hd x q.left_order)).symm

end StanleyM3.SixDetails
