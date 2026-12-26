module
public import StanleyM3.Connected.Jet

/-! Multiplicity-weighted differentiation reads precisely one original
weight. For fixed number of marks the intervals for different powers
of p_a are disjoint, including at their endpoints. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e b k i j n : ℕ} {l h u v : Multiset RTree} {F : R}

theorem J_layer (r e b n k i : ℕ) (F : R) :
    ((J r e b (layer F n)).coeff k).coeff i =
    if i+b*r = n then ((J r e b F).coeff k).coeff i else 0 := by
  rw [J_def,J_def,coeff_X_pow_mul',coeff_X_pow_mul']
  split
  · rw [coeff_xi,coeff_xi,pd_layer]
    split
    · next hn =>
      by_cases he : i+b*r = n
      · subst n
        rw [Nat.add_sub_cancel,ite_eq_left rfl]
        have hl : layer (layer (pd r b F) i) i = layer (pd r b F) i := by
          rw [layer,layer_pure,coeff_C_mul_X_pow,ite_eq_left rfl]
        rw [hl]
      rw [ite_eq_right he,layer_pure_zero (layer_pure _ _) (show i ≠ n-b*r by omega),
        map_zero,coeff_zero]
    rw [ite_eq_right (show i+b*r ≠ n by omega)]
    simp [layer]
  simp

theorem J_weight (hw : layer F (i+b*r) = 0) :
    ((J r e b F).coeff k).coeff i = 0 := by
  have h := J_layer r e b (i+b*r) k i F
  rwa [hw,map_zero,coeff_zero,coeff_zero,ite_eq_left rfl,eq_comm] at h

/-- The rows L_{j,b}, with no division by b!. -/
def Lmark (a r e b k : ℕ) (l h u v : Multiset RTree) (j : ℕ) : ℚ[X] :=
  (J r e b (col a l h u v j)).coeff k

theorem mark_window (q : Pair a m s l h u v)
    (hn : (Lmark a r e b k l h u v j).coeff i ≠ 0) :
    (m-1)*a+s < i+b*r+a*j ∧ i+b*r+a*j ≤ m*a+s := by
  constructor
  · by_contra! hle
    exact hn (J_weight (layers_agree (q.col_low j) (by omega)))
  · by_contra! hlt
    exact hn (J_weight (q.col_high hlt))

theorem mark_window_unique (q : Pair a m s l h u v) {j' : ℕ}
    (h₁ : (Lmark a r e b k l h u v j).coeff i ≠ 0)
    (h₂ : (Lmark a r e b k l h u v j').coeff i ≠ 0) : j = j' := by
  have h := mark_window q h₁
  have g := mark_window q h₂
  have hm : m*a = (m-1)*a+a := by
    have := q.three
    exact (congrArg (· * a) (show m=m-1+1 by omega)).trans (Nat.succ_mul ..)
  rcases lt_trichotomy j j' with e|e|e
  · have := Nat.mul_le_mul_left a e
    rw [Nat.mul_succ] at this
    omega
  · exact e
  · have := Nat.mul_le_mul_left a e
    rw [Nat.mul_succ] at this
    omega

def alternating (m : ℕ) (f : ℕ → ℚ[X]) :=
  ∑ j ∈ Finset.range (m+1), f j * (-1)^j

theorem alternating_coeff (q : Pair a m s l h u v) (hj : j ≤ m)
    (hn : (Lmark a r e b k l h u v j).coeff i ≠ 0) :
    (alternating m (Lmark a r e b k l h u v)).coeff i =
      (Lmark a r e b k l h u v j).coeff i * (-1)^j := by
  have hc (f : ℚ[X]) (n : ℕ) :
      (f * (-1)^n).coeff i = f.coeff i * (-1)^n := by
    rw [show (-1:ℚ[X])^n = C ((-1:ℚ)^n) by simp,coeff_mul_C]
  rw [alternating,finsetSum_coeff,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr
    (Nat.lt_succ_of_le hj)),hc]
  intro j' _ hne
  rw [hc]
  by_cases h0 : (Lmark a r e b k l h u v j').coeff i = 0
  · rw [h0,zero_mul]
  exact (hne (mark_window_unique q h0 hn)).elim

theorem alternating_ne (q : Pair a m s l h u v) (hj : j ≤ m)
    (hn : (Lmark a r e b k l h u v j).coeff i ≠ 0) :
    (alternating m (Lmark a r e b k l h u v)).coeff i ≠ 0 := by
  rw [alternating_coeff q hj hn]
  exact mul_ne_zero hn (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem alternating_top {f : ℕ → ℚ[X]} (hz : ∀ j < m, f j = 0) :
    alternating m f = f m * (-1)^m := by
  rw [alternating,Finset.sum_range_succ]
  have h : (∑ i ∈ Finset.range m, f i * (-1)^i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hz i (Finset.mem_range.mp hi),zero_mul]
  rw [h,zero_add]

/-- Evaluate only the marked coefficients, holding the chosen root fixed.
The omitted chain-rule terms are treated separately. -/
def along (a m r e b : ℕ) (l h u v : Multiset RTree) (A : R) : Bi :=
  ∑ j ∈ Finset.range (m+1), J r e b (col a l h u v j) * xi (A^j)

def RowsLow (a m r e b k : ℕ) (l h u v : Multiset RTree) : Prop :=
  ∀ j ≤ m, X^k ∣ J r e b (col a l h u v j)

theorem along_coeff {A : R} (hA : (xi A).coeff 0 = -1)
    (hl : RowsLow a m r e b k l h u v) :
    (along a m r e b l h u v A).coeff k = alternating m (Lmark a r e b k l h u v) := by
  rw [along,finsetSum_coeff,alternating]
  apply Finset.sum_congr rfl
  intro j hj
  have hc : (xi (A^j)).coeff 0 = (-1)^j := by
    rw [map_pow,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hA]
  rw [coeff_first_left (hl j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))),hc]
  rfl

theorem along_low (q : Pair a m s l h u v) {A : R} (hA : (xi A).coeff 0 = -1)
    (hl : X^k ∣ along a m r e b l h u v A) : RowsLow a m r e b k l h u v := by
  induction k with
  | zero => intro j hj; simp
  | succ k ih =>
    have hg := ih (dvd_lower hl (Nat.le_succ _))
    have hz := X_pow_dvd_iff.mp hl k (Nat.lt_succ_self _)
    rw [along_coeff hA hg] at hz
    intro j hj
    apply dvd_step (hg j hj)
    ext i
    rw [coeff_zero]
    by_contra hne
    exact alternating_ne q hj (show (Lmark a r e b k l h u v j).coeff i ≠ 0 from hne)
      (by rw [hz,coeff_zero])

theorem along_first (q : Pair a m s l h u v) {A : R} {f : ℚ[X]}
    (hA : (xi A).coeff 0 = -1) (hl : At (along a m r e b l h u v A) k f) :
    RowsLow a m r e b k l h u v ∧ alternating m (Lmark a r e b k l h u v) = f := by
  have h := along_low q hA hl.low
  exact ⟨h,(along_coeff hA h).symm.trans hl.value⟩

end StanleyM3.Connected

