module
public import StanleyM3.M3.Start

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_comm)
open Connected (pderiv_complete pderiv_layer)
open HFT (cut cut_wt)

/-- Iteration in the maximum-size variable, with no division by factorials. -/
def pd (a j : ℕ) (F : R) := (pderiv a)^[j] F

@[simp] theorem pd_zero (a : ℕ) (F : R) : pd a 0 F = F := rfl

theorem pd_succ (a j : ℕ) (F : R) : pd a (j+1) F = pderiv a (pd a j F) :=
  Function.iterate_succ_apply' _ _ _

theorem pd_comm (F : R) (a b j : ℕ) : pderiv b (pd a j F) = pd a j (pderiv b F) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,pd_succ,pderiv_comm,ih]

@[simp] theorem pd_zero_poly (a j : ℕ) : pd a j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,ih,map_zero]

theorem pd_sub (F G : R) (a j : ℕ) : pd a j (F-G) = pd a j F - pd a j G := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,ih,map_sub,pd_succ,pd_succ]

theorem pd_const_mul (ha : pderiv a F = 0) (G : R) (j : ℕ) :
    pd a j (F*G) = F*pd a j G := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,ih,pderiv_mul,ha,zero_mul,zero_add,pd_succ]

theorem pd_layer (F : R) (a j n : ℕ) :
    pd a j (layer F n) =
      if j*a ≤ n then layer (pd a j F) (n-j*a) else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pd_succ,ih,Nat.succ_mul,pd_succ]
    split
    · rw [pderiv_layer,Nat.sub_sub]
      congr 1
      exact propext (by omega)
    rw [map_zero,ite_eq_right (by omega)]

theorem pd_complete (F : R) (ha : 0 < a) (hn : j*a ≤ n) :
    pd a j (complete n F) =
      j • layer (pd a (j-1) F) (n-j*a) + complete (n-j*a) (pd a j F) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul] at hn
    rw [pd_succ,ih (by omega),map_add,map_nsmul,pderiv_layer,
      ite_eq_left (by omega),Nat.sub_sub,pderiv_complete _ ha (by omega),
      Nat.sub_sub,Nat.succ_mul,Nat.add_sub_cancel,pd_succ]
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.add_sub_cancel,pd_succ a j,add_smul (j+1) 1,one_smul,add_assoc]

theorem zero_delta (q : Pair a m s l h u v) :
    complete (m*a+s+1) (delta l h u v) = 0 := by
  have e := q.eqU
  rw [U,U,order_node,order_node,q.size,q.swap.size,P_node,P_node,forest_add,forest_add] at e
  rw [delta,complete]
  simp only [layer,map_sub,coeff_sub,mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr e

theorem cut_layer (F : R) (r i : ℕ) : cut r (layer F i) = layer (cut r F) i := by
  rw [layer,layer,cut_wt,coeff_map]
  rfl

def lowComplete (r n : ℕ) (F : R) :=
  ∑ i ∈ Finset.range n, cut r (p (n-i)) * layer F i

theorem cut_completion (F : R) (r n : ℕ) :
    cut r (complete n F) = lowComplete r n (cut r F) := by
  simp only [complete,map_sum,map_mul,cut_layer,lowComplete]

theorem comp0 (hz : complete n F = 0) (ha : 0 < a) (r : ℕ)
    (he : n = j*a + i) :
    j • layer (cut r (pd a (j-1) F)) i + lowComplete r i (cut r (pd a j F)) = 0 := by
  have h := congrArg (fun G => cut r (pd a j G)) hz
  rw [pd_complete F ha (by omega),show n-j*a=i by omega,map_add,map_nsmul,
    cut_layer,cut_completion,pd_zero_poly,map_zero] at h
  exact h

theorem pd_relation (hd : pderiv b F = E * pderiv a F) (he : pderiv a E = 0)
    (j : ℕ) : pderiv b (pd a j F) = E * pd a (j+1) F := by
  rw [pd_comm,hd,pd_const_mul he,pd_succ,← pd_comm]

/-- The second recurrence, indexed by the weight remaining after the
exceptional component and j ordinary maximal marks have been taken. -/
theorem comp1 (hz : complete n F = 0) (ha : 0 < a) (hb : 0 < b)
    (hd : pderiv b F = E * pderiv a F) (he : pderiv a E = 0) (r : ℕ)
    (hn : n = j*a + b + i) :
    j • layer (cut r E * cut r (pd a j F)) i + layer (cut r (pd a j F)) i +
      lowComplete r i (cut r E * cut r (pd a (j+1) F)) = 0 := by
  have h := congrArg (fun G => cut r (pderiv b (pd a j G))) hz
  rw [pd_complete F ha (by omega),map_add (pderiv b),map_nsmul,pderiv_layer,
    ite_eq_left (by omega),pderiv_complete _ hb (by omega),
    show n-j*a-b=i by omega,pd_relation hd he,pd_relation hd he,
    map_add,map_nsmul,map_add,cut_layer,cut_layer,cut_completion,map_mul,map_mul,
    pd_zero_poly,map_zero,map_zero,← add_assoc] at h
  cases j with
  | zero => simpa only [zero_smul,zero_add] using h
  | succ j => rwa [Nat.add_sub_cancel] at h

end StanleyM3.M3
