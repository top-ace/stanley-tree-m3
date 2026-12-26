module
public import StanleyM3.Pairing.Gamma
public import StanleyM3.M3.Shift

/-! Free costs commute with partial differentiation. Conversely, the
ordinary prefix and the prefixes of all changed partials control the
entire free-cost prefix, since each remaining coefficient is independent
of all changed variables. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {c : ℕ → ℕ}

def CostLow (c : ℕ → ℕ) (n : ℕ) (F : R) := X^n ∣ cost c F

theorem cost_eval (c : ℕ → ℕ) (F : R) : (cost c F).eval 1 = F := by
  induction F using MvPolynomial.induction_on with
  | C x => simp [cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add _ _ h k => rw [map_add,eval_add,h,k]
  | mul_X F i h => rw [map_mul,cost_p,eval_mul,h,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]

theorem cost_mul_p (c : ℕ → ℕ) (F : R) (j i : ℕ) :
    (cost c (F*p j)).coeff i =
      if c j ≤ i then (cost c F).coeff (i-c j) * p j else 0 := by
  rw [map_mul,cost_p,← mul_assoc,coeff_mul_X_pow',coeff_mul_C]

theorem cost_partial (c : ℕ → ℕ) (F : R) (i v : ℕ) :
    pderiv v ((cost c F).coeff i) =
      if c v ≤ i then (cost c (pderiv v F)).coeff (i-c v) else 0 := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C a => cases i <;> simp [cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    rw [map_add,coeff_add,map_add (pderiv v),hf,hg,map_add (pderiv v),
      map_add (cost c),coeff_add]
    split <;> simp
  | mul_X F j hf =>
    rw [cost_mul_p,pderiv_mul]
    by_cases hj : j = v
    · subst j
      rw [pderiv_X_self,mul_one,map_add (cost c),coeff_add,cost_mul_p]
      by_cases hi : c v ≤ i
      · rw [ite_eq_left hi,ite_eq_left hi,pderiv_mul,hf,p,pderiv_X_self,mul_one]
        split <;> simp
      rw [ite_eq_right hi,ite_eq_right hi,map_zero]
    rw [pderiv_X_of_ne hj,mul_zero,add_zero,cost_mul_p]
    by_cases hji : c j ≤ i
    · rw [ite_eq_left hji,pderiv_mul,p,pderiv_X_of_ne hj,mul_zero,add_zero,hf]
      split_ifs <;> first | omega | simp [show i-c j-c v = i-c v-c j by omega]
    rw [ite_eq_right hji,map_zero,ite_eq_right (show ¬ c j ≤ i-c v by omega)]
    simp

theorem cost_degree (hc : ∀ j, c j ≤ j) (F : R) (i : ℕ) :
    (cost c (layer F i)).natDegree ≤ i := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C a => cases i <;> simp [cost,layer,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    rw [Connected.layer_add,map_add]
    exact natDegree_add_le_of_degree_le (hf i) (hg i)
  | mul_X F j hf =>
    rw [layer_mul_p]
    split
    · rw [map_mul,cost_p]
      apply natDegree_mul_le.trans
      exact (Nat.add_le_add (hf _) (natDegree_C_mul_X_pow_le _ _)).trans (by have := hc j; omega)
    simp

theorem cost_fixed (hc : ∀ j ≤ L, c j = j) (hd : (wt F).natDegree ≤ L) :
    cost c F = wt F := by
  have he (i) (hi : i ≤ L) : cost c (layer F i) = wt (layer F i) := by
    clear hd
    induction F using MvPolynomial.induction_on generalizing i with
    | C a => cases i <;> simp [cost,layer,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
    | add F G hf hg => rw [Connected.layer_add,map_add,map_add,hf _ hi,hg _ hi]
    | mul_X F j hf =>
      rw [layer_mul_p]
      split
      · rw [map_mul,map_mul,hf _ (by omega),cost_p,wt_p,hc j (by omega)]
      simp
  rw [expand (Nat.lt_succ_of_le hd),map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => he _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

def eraseChanged (c : ℕ → ℕ) : R →ₐ[ℚ] R :=
  MvPolynomial.aeval fun i => if c i = i then p i else 0

theorem erase_cost (c : ℕ → ℕ) (F : R) :
    (cost c F).map (eraseChanged c).toRingHom = (wt F).map (eraseChanged c).toRingHom := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [cost,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg => rw [map_add,map_add,Polynomial.map_add,Polynomial.map_add,hf,hg]
  | mul_X F i hf =>
    rw [map_mul,map_mul,Polynomial.map_mul,Polynomial.map_mul,hf,cost_p,wt_p]
    by_cases hi : c i = i
    · rw [hi]
    simp [eraseChanged,p,hi]

namespace CostLow

theorem mono (h : CostLow c n F) (hm : m ≤ n) : CostLow c m F :=
  dvd_trans (pow_dvd_pow _ hm) h

theorem add (h : CostLow c n F) (k : CostLow c n G) : CostLow c n (F+G) := by
  unfold CostLow at *
  rw [map_add]
  exact dvd_add h k

theorem sub (h : CostLow c n F) (k : CostLow c n G) : CostLow c n (F-G) := by
  unfold CostLow at *
  rw [map_sub]
  exact dvd_sub h k

theorem mul (h : CostLow c n F) (k : CostLow c m G) : CostLow c (n+m) (F*G) := by
  unfold CostLow at *
  rw [map_mul,pow_add]
  exact mul_dvd_mul h k

theorem left (h : CostLow c n F) (G : R) : CostLow c n (G*F) := by
  unfold CostLow at *
  rw [map_mul]
  exact dvd_mul_of_dvd_right h _

theorem pd (h : CostLow c n F) (i : ℕ) : CostLow c (n-c i) (pderiv i F) := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have he := cost_partial c F (j+c i) i
  rwa [X_pow_dvd_iff.mp h _ (by omega),map_zero,ite_eq_left (Nat.le_add_left _ _),
    Nat.add_sub_cancel,eq_comm] at he

theorem original (h : CostLow c n F) (hc : ∀ i, c i ≤ i) : Agree n F 0 := by
  apply agree_zero.mpr
  intro i hi
  have he : cost c (layer F i) = 0 := by
    ext j : 2
    rw [coeff_zero]
    by_cases hj : j < n
    · rw [← (cost_graded c).comm,X_pow_dvd_iff.mp h j hj]
      simp [layer]
    exact coeff_eq_zero_of_natDegree_lt ((cost_degree hc F i).trans_lt (by omega))
  rw [← cost_eval c (layer F i),he,eval_zero]

theorem of_partials (h : Agree n F 0)
    (hp : ∀ i, c i ≠ i → CostLow c (n-c i) (pderiv i F)) : CostLow c n F := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have he : eraseChanged c ((cost c F).coeff j) = (cost c F).coeff j := by
    apply HFT.unchanged
    intro i hi
    by_cases hh : c i = i
    · simp [p,hh]
    have hz : pderiv i ((cost c F).coeff j) = 0 := by
      rw [cost_partial]
      split
      · exact X_pow_dvd_iff.mp (hp i hh) _ (by omega)
      rfl
    exact (avoids hz hi).elim
  have hh := congrArg (fun P : R[X] => P.coeff j) (erase_cost c F)
  rw [coeff_map,coeff_map,show (wt F).coeff j = 0 from layers_agree h hj,map_zero] at hh
  exact he.symm.trans hh

theorem of_high (h : Agree n F 0) (hd : (wt F).natDegree ≤ a)
    (hc : ∀ i ≤ L, c i = i)
    (hp : ∀ i, c i ≠ i → a-i ≤ L ∧ Agree (n-c i) (pderiv i F) 0) : CostLow c n F := by
  apply of_partials h
  intro i hi
  obtain ⟨hb,he⟩ := hp i hi
  rw [CostLow,cost_fixed hc ((pd_bound hd i).trans hb)]
  simpa only [sub_zero] using agree_iff.mp he

end CostLow

end StanleyM3.Pairing

