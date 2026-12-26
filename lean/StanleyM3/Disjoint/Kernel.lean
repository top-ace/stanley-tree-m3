module
public import StanleyM3.Disjoint.Diagonal

/-! Passing a marked component through a fixed frame gives a kernel
whose constant terms have support only at positions along the frame list. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open HFT.High (barR)
variable {a m s c k d r i j n e : ℕ} {l h u v : Multiset RTree}
variable {x y w z : RTree} {F G : Series}
namespace Conv

def crossFrame (w : RTree) (K : Rows) : Rows :=
  PowerSeries.mk fun j => if w.order ≤ j then
    repair j (geom w.P * PowerSeries.coeff (j-w.order) K) else 0

theorem cross_coeff (w : RTree) (K : Rows) (j : ℕ) :
    PowerSeries.coeff j (crossFrame w K) =
      if w.order ≤ j then repair j (geom w.P * PowerSeries.coeff (j-w.order) K) else 0 :=
  PowerSeries.coeff_mk ..

theorem cross_mul (w : RTree) (K : Rows) (F : Series) (j : ℕ) :
    PowerSeries.coeff (w.order+j) (crossFrame w K * diag F) =
      repair (w.order+j) (geom w.P * PowerSeries.coeff j (K * diag F)) := by
  rw [mul_comm _ (diag F),mul_comm K,PowerSeries.coeff_mul,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum,repair_sum]
  rw [← sum_subset (s₁ := range (j+1)) (range_mono (by omega : j+1 ≤ w.order+j+1))]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [cross_coeff,ite_eq_left (by omega),show w.order+j-i-w.order=j-i by omega,
      mul_comm (PowerSeries.coeff i _),mul_comm (PowerSeries.coeff i _),← mul_assoc,
      repair_diag _ _ (by omega)]
  intro i hi hn
  simp only [mem_range] at hi hn
  rw [cross_coeff,ite_eq_right (by omega),mul_zero]

def kernel : List RTree → Rows
  | [] => 1
  | w::p => 1 + crossFrame w (kernel p * invRows (diag (geom w.P)))

theorem kernel_zero (p : List RTree) : PowerSeries.coeff 0 (kernel p) = 1 := by
  cases p with
  | nil => rw [kernel,PowerSeries.coeff_one]; simp
  | cons w p =>
    rw [kernel,map_add,cross_coeff,ite_eq_right (not_le_of_gt w.order_pos),add_zero,
      PowerSeries.coeff_one]; simp

theorem kernel_step (w : RTree) (p : List RTree) (F : Series) (j : ℕ) :
    PowerSeries.coeff (w.order+j) (kernel (w::p) * diag (geom w.P*F)) =
      PowerSeries.coeff (w.order+j) (diag (geom w.P*F)) +
        repair (w.order+j) (geom w.P * PowerSeries.coeff j (kernel p * diag F)) := by
  rw [kernel,add_mul,one_mul,map_add,cross_mul,diag_mul,← mul_assoc (kernel p * _),
    mul_assoc (kernel p) _ (diag (geom w.P)),inv_mul (diag_unit (geom_zero (P_zero w))),mul_one]

theorem kernel_const (w : RTree) (p : List RTree) (hi : 0 < i) :
    (PowerSeries.coeff i (kernel (w::p))).coeff 0 =
      if w.order ≤ i then (PowerSeries.coeff (i-w.order) (kernel p)).coeff 0 else 0 := by
  rw [kernel,map_add,PowerSeries.coeff_one,ite_eq_right (by omega),zero_add,cross_coeff]
  split
  · rw [repair_origin hi,Obstruction.mul_0,geom_zero (P_zero w),one_mul,
      ← atZero_coeff,map_mul,atZero_inv (geom_zero (P_zero w)),mul_one,atZero_coeff]
  rw [coeff_zero]

theorem kernel_short (p : List RTree) (hi : span p < i) :
    (PowerSeries.coeff i (kernel p)).coeff 0 = 0 := by
  induction p generalizing i with
  | nil => rw [kernel,PowerSeries.coeff_one,ite_eq_right (by omega),coeff_zero]
  | cons w p ih =>
    rw [span] at hi
    rw [kernel_const w p (by omega),ite_eq_left (by omega)]
    exact ih (by omega)

theorem kernel_binary (p : List RTree) (i : ℕ) :
    (PowerSeries.coeff i (kernel p)).coeff 0 = 0 ∨
    (PowerSeries.coeff i (kernel p)).coeff 0 = 1 := by
  induction p generalizing i with
  | nil => rw [kernel,PowerSeries.coeff_one]; split <;> simp
  | cons w p ih =>
    rcases i.eq_zero_or_pos with rfl|hi
    · rw [kernel_zero]; simp
    rw [kernel_const w p hi]
    split
    · exact ih _
    exact .inl rfl

end Conv
end StanleyM3.Disjoint
