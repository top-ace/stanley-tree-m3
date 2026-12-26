module
public import StanleyM3.Connected.JetProduct

/-! When the extra mark carries a positive power of ξ, every term of
the chain rule that differentiates the root is one order too high.
Keeping the two derivatives separate makes this triangular argument
independent of Taylor series. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e i j k : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {P Q : Bi} {A F : R} {f : ℚ[X]}

theorem At.congr (h : At P k f) (e : X^(k+1) ∣ P-Q) : At Q k f := by
  have hh := X_pow_dvd_iff.mp e k (Nat.lt_succ_self _)
  rw [coeff_sub,sub_eq_zero] at hh
  exact ⟨by
    have hd := dvd_sub h.low (dvd_lower e (Nat.le_succ _))
    rwa [sub_sub_cancel] at hd,hh.symm.trans h.value⟩

theorem dvd_extra (h : X^k ∣ P) (hQ : Q.coeff 0 = 0) : X^(k+1) ∣ P*Q := by
  exact dvd_step (dvd_mul_of_dvd_left h Q) (by rw [coeff_first_left h,hQ,mul_zero])

theorem chain_one (q : Pair a m s l h u v) (he : 0 < e)
    (h0 : RowsLow a m r e 0 k l h u v) (A : R) :
    X^(k+1) ∣ J r e 1 (subst a A (delta l h u v)) - along a m r e 1 l h u v A := by
  rw [delta_sum q,map_sum,along,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := h0 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [J_zero] at h
  rw [J_one_mul,add_sub_cancel_left]
  exact dvd_extra h (J_constant he (by decide) _)

theorem chain_two (q : Pair a m s l h u v) (he : 0 < e)
    (h0 : RowsLow a m r e 0 k l h u v) (h1 : RowsLow a m r e 1 k l h u v) (A : R) :
    X^(k+1) ∣ J r e 2 (subst a A (delta l h u v)) - along a m r e 2 l h u v A := by
  rw [delta_sum q,map_sum,along,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h := h0 j hj'
  rw [J_zero] at h
  rw [J_two_mul,add_assoc,add_sub_cancel_left]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_extra (h1 j hj') (J_constant he (by decide) _)) _)
    (dvd_extra h (J_constant he (by decide) _))

theorem jet_forest_positive (he : 0 < e) (v : Multiset RTree) :
    JetAt r e 0 (forest v) 1 0 0 :=
  ⟨⟨by simp,xi_forest_zero v⟩,⟨by simp,J_constant he (by decide) _⟩,
   ⟨by simp,J_constant he (by decide) _⟩⟩

/-- An aligned row at a positive mark scale. -/
structure Trial (a m s r e : ℕ) (l h u v : Multiset RTree) (x : RTree) : Prop
    extends Direct a m s r l h u v where
  member : x ∈ l
  positive : 0 < e
  aligned : Aligned r e x h

namespace Trial
variable (w : Trial a m s r e l h u v x)
include w

theorem evaluated :
    JetAt r e (rowOrder x h) (subst a (-tailQ x) (delta l h u v))
      (-rowProduct x h) (-rowMark r e 1 x h) (-rowMark r e 2 x h) := by
  rw [delta_root w.pair w.member]
  have h0 := (jet_product w.toDirect w.member w.aligned (b := h) (fun _ hy => hy)).1
  simpa only [Nat.add_zero,mul_one,mul_zero,add_zero] using
    (h0.mul (jet_forest_positive w.positive v)).neg

theorem low_zero : RowsLow a m r e 0 (rowOrder x h) l h u v :=
  (unmarked_first w.pair w.member r e).1

theorem first :
    RowsLow a m r e 1 (rowOrder x h) l h u v ∧
    alternating m (Lmark a r e 1 (rowOrder x h) l h u v) = -rowMark r e 1 x h :=
  along_first w.pair (xi_root_zero x)
    (w.evaluated.dot.congr (chain_one w.pair w.positive w.low_zero _))

theorem second :
    RowsLow a m r e 2 (rowOrder x h) l h u v ∧
    alternating m (Lmark a r e 2 (rowOrder x h) l h u v) = -rowMark r e 2 x h :=
  along_first w.pair (xi_root_zero x)
    (w.evaluated.second.congr (chain_two w.pair w.positive w.low_zero w.first.1 _))

theorem estimates :
    ProductBounds (a-r) m (rowDegree x h) (rowProduct x h)
      (rowMark r e 1 x h) (rowMark r e 2 x h) (∀ z ∈ h, variation r e x z = 0) := by
  rw [← w.pair.lenR]
  exact (jet_product w.toDirect w.member w.aligned (b := h) (fun _ hy => hy)).2

theorem first_low (hj : j+1 < m) : Lmark a r e 1 (rowOrder x h) l h u v j = 0 := by
  apply alternating_low w.pair w.sizes.2.1.le _ hj
  rw [w.first.2,natDegree_neg]
  exact w.estimates.strict.le.trans (w.degree_le w.member)

theorem second_low (hj : j+2 < m) : Lmark a r e 2 (rowOrder x h) l h u v j = 0 := by
  apply alternating_low w.pair w.sizes.2.1.le _ hj
  rw [w.second.2,natDegree_neg]
  exact w.estimates.upper.trans (w.degree_le w.member)

end Trial
end StanleyM3.Connected

