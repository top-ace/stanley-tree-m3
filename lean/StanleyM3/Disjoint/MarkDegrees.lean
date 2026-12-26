module
public import StanleyM3.Disjoint.Filter

/-! Degree in the chosen increments after specialization. If all selected
marks exceed half the ambient order, each factor has increment degree at
most one. Positive root-variable powers lower this bound strictly. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open HighCol (scaled factors)
open MvPolynomial (pderiv)
variable {a m n j s c k w : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {S : Finset ℕ} {d : ℕ → ℕ} {P Q : R[X]} {F G : R}

def Sparse (d : ℕ → ℕ) (n : ℕ) (P : R[X]) := ∀ j, Thin d n (P.coeff j)

theorem Sparse.zero (d : ℕ → ℕ) (n : ℕ) : Sparse d n 0 := by
  intro j; simp [Thin]

theorem Sparse.one (d : ℕ → ℕ) : Sparse d 0 1 := by
  intro j; rw [coeff_one]; split <;> simp [Thin]

theorem Sparse.mono (hp : Sparse d n P) (hn : n ≤ m) : Sparse d m P :=
  fun j => le_trans (hp j) hn

theorem Sparse.add (hp : Sparse d n P) (hq : Sparse d n Q) : Sparse d n (P+Q) := by
  intro j; rw [coeff_add]; exact (hp j).add (hq j)

theorem Sparse.sub (hp : Sparse d n P) (hq : Sparse d n Q) : Sparse d n (P-Q) := by
  intro j; rw [coeff_sub]; exact (hp j).sub (hq j)

theorem Sparse.mul (hp : Sparse d n P) (hq : Sparse d m Q) : Sparse d (n+m) (P*Q) := by
  intro j
  rw [Thin,coeff_mul,map_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun t _ => (hp t.1).mul (hq t.2)

theorem Sparse.sum {ι : Type} (s : Finset ι) {f : ι → R[X]}
    (hf : ∀ i ∈ s, Sparse d n (f i)) : Sparse d n (∑ i ∈ s, f i) := by
  intro j
  rw [Thin,finsetSum_coeff,map_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun t ht => hf t ht j

theorem Sparse.constant (h : Thin d n F) : Sparse d n (C F) := by
  intro j; rw [coeff_C]; split
  · exact h
  simp [Thin]

theorem degree_factors (f : RTree → R[X]) (l : Multiset RTree) :
    (factors f l).natDegree ≤ l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [HighCol.factors]
  | cons x l ih =>
    rw [HighCol.factors_cons,Multiset.card_cons,Nat.add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add (by simp) ih)

theorem factor_bound {f : RTree → R[X]} (hf : ∀ x ∈ l, Sparse d 1 (f x)) (i : ℕ) :
    Sparse d (l.card-i) ((factors f l).coeff i) := by
  induction l using Multiset.induction_on generalizing i with
  | empty =>
    rw [HighCol.factors,Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split
    · exact (Sparse.one d).mono (Nat.zero_le _)
    exact Sparse.zero _ _
  | cons x l ih =>
    have hx := hf x (by simp)
    have hh := ih (fun y hy => hf y (by simp [hy]))
    rw [HighCol.factors_cons,add_mul,coeff_add,coeff_C_mul,Multiset.card_cons]
    cases i with
    | zero =>
      rw [coeff_X_mul_zero,zero_add,Nat.add_comm]
      exact hx.mul (hh 0)
    | succ i =>
      rw [coeff_X_mul,Nat.add_sub_add_right]
      apply (hh i).add
      by_cases hi : i < l.card
      · exact (hx.mul (hh (i+1))).mono (by omega)
      have hd := degree_factors f l
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (factors f l).natDegree < i+1),mul_zero]
      exact Sparse.zero _ _

theorem cost_encoded (hd : d 0 = 0) (he : d 1 = 0) (F : R) :
    cost d (encode F) = C (encode F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [encode,cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hF hG => rw [map_add,map_add,hF,hG,map_add]
  | mul_X F i hF =>
    rw [map_mul,map_mul,hF,encode_p,map_mul,map_pow,cost_p,cost_p,hd,he,pow_zero,mul_one,mul_one,
      map_mul,map_mul,map_pow]

theorem sparse_base (hd : d 0 = 0) (he : d 1 = 0) (F : R) : Sparse d 0 (base encode F) := by
  intro j
  rw [Thin,base_coeff,cost_encoded hd he,natDegree_C]

def free (S : Finset ℕ) := moved (base encode) (pay S (fun _ => 0) (fun _ => 1))

theorem free_graded (S : Finset ℕ) : Graded (free S) := moved_graded encode_pure _ _ _

theorem free_p (S : Finset ℕ) (i : ℕ) :
    free S (p i) = C (encode (p i))*X^i + (if i ∈ S then C (p i) else 0) := by
  simp [free,moved_p,base_p,pay]

theorem free_linear (hh : ∀ i ∈ S, i ≤ a ∧ a < 2*i)
    (hf : (wt F).natDegree ≤ a) :
    free S F = base encode F + ∑ i ∈ S, C (p i)*base encode (pderiv i F) := by
  rw [free,moved_eq (pay_zero S _ _)]
  · simp only [pay,Nat.cast_one,map_one,pow_zero,mul_one,one_mul]
    congr 1
    exact sum_congr rfl fun i hi => by rw [ite_eq_left hi]
  intro i hi j hj
  have := hh _ hi
  have := hh _ hj
  rw [Connected.pderiv_of_degree ((pd_bound hf i).trans_lt (by omega : a-i < j)),map_zero]


structure Tall (a : ℕ) (S : Finset ℕ) (d : ℕ → ℕ) : Prop where
  tall : ∀ i ∈ S, i ≤ a ∧ a < 2*i
  counted : ∀ i ∈ S, d i ≤ 1
  zero : d 0 = 0
  one : d 1 = 0

variable {q : Alpha a m s c k l h u v}

namespace Tall
variable (hh : Tall a S d)
include hh

theorem sparse (hf : (wt F).natDegree ≤ a) : Sparse d 1 (free S F) := by
  rw [free_linear hh.tall hf]
  refine ((sparse_base hh.zero hh.one F).mono (by decide : 0 ≤ 1)).add (Sparse.sum _ ?_)
  intro i hi
  have ht : Thin d 1 (p i) := by
    rw [Thin,cost_p]
    exact (natDegree_C_mul_X_pow_le ..).trans (hh.counted i hi)
  exact (Sparse.constant ht).mul (sparse_base hh.zero hh.one _)

theorem slope (hx : x.order = a) : Sparse d 1 (scaled (free S) x) :=
  hh.sparse (Obstruction.tail_bound hx)

theorem column (p : Pair a m s l h u v) (j : ℕ) :
    Sparse d (m-j) ((factors (scaled (free S)) l - factors (scaled (free S)) h).coeff j) := by
  have hl := factor_bound (f := scaled (free S)) (l := l) (fun _ hx => hh.slope (p.left _ hx)) j
  have hr := factor_bound (f := scaled (free S)) (l := h) (fun _ hx => hh.slope (p.right _ hx)) j
  rw [p.lenL] at hl
  rw [p.lenR] at hr
  rw [coeff_sub]
  exact hl.sub hr

theorem minor (q : Alpha a m s c k l h u v) : Sparse d 1 (free S (forest u - forest v)) := by
  apply hh.sparse
  rw [map_sub]
  have hs := q.small_lt.trans q.smaller
  exact (natDegree_sub_le ..).trans (max_le
    ((forest_bound u).1.trans (q.totL.trans_le hs.le))
    ((forest_bound v).1.trans (q.totR.trans_le hs.le)))

end Tall

def Main (S : Finset ℕ) (l h : Multiset RTree) :=
  factors (scaled (free S)) l - factors (scaled (free S)) h

structure Leading (a : ℕ) (l h u v : Multiset RTree) (S : Finset ℕ) (w : ℕ) : Prop where
  full : ∀ i, X^w ∣ (transformed a l h u v (free S)).coeff i
  monic : Precision (scaled (free S)) l h w
  small : (free S (forest u-forest v)).coeff w = 0
  positive : ∀ i, 0 < i → X^(w+1) ∣ (Main S l h).coeff i

theorem filtered (q : Alpha a m s c k l h u v) (hh : Tall a S d)
    (hd : ∀ i, X^w ∣ (transformed a l h u v (free S)).coeff i)
    {b : R} (hb : layer b 0 = -1)
    (he : High d m ((stage (transformed a l h u v (free S)) w).eval b)) :
    Leading a l h u v S w := by
  have hp := remove_minor q.toPair (free_graded S) hd
  obtain ⟨hs,hg⟩ := high_core q.toPair (free_graded S) hd hb he (hh.minor q w)
  refine ⟨hd,hp,hs,fun i hi => X_pow_dvd_iff.mpr fun j hj => ?_⟩
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hj
  · exact (hh.column q.toPair _ _).zero (hg _) (by have := q.three; omega)
  exact X_pow_dvd_iff.mp (hp _) _ hj


end StanleyM3.Disjoint
