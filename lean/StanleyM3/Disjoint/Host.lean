module
public import StanleyM3.Disjoint.Kernel

/-! The convolution identity for a pair of branches sharing an initial
string of frames. At the last frame the derivative on the lower
branch is common and the completion of the varying factor cancels. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open HFT.High (barR)
variable {a m s c k d r i j n e : ℕ} {l h u v : Multiset RTree}
variable {x y w z : RTree} {F G : Series}
namespace Conv

theorem diag_sub (F G : Series) : diag (F-G) = diag F - diag G := by
  ext1 j
  rw [map_sub,diag_coeff,diag_coeff,diag_coeff,coeff_sub,map_sub,sub_mul]

theorem eval_equal (hw : w.order = z.order) :
    (geom w.P - geom z.P).eval 1 = 0 := by
  rw [eval_sub,geom_eval,geom_eval,HighCol.bar_P,HighCol.bar_P,hw,sub_self]

theorem frame_initial (hw : w.order = z.order) (ho : x.order = y.order)
    (hh : w.order < x.order-j) (hc : markAt x j = markAt y j) :
    markAt (link w x) (w.order+j) - markAt (link z y) (w.order+j) =
      PowerSeries.coeff (w.order+j) (diag (geom (link w x).P - geom (link z y).P)) +
        (geom w.P - geom z.P) * markAt x j := by
  rw [mark_frame hh (by omega),show markAt (link z y) (w.order+j) =
    markAt (link z y) (z.order+j) by rw [hw],
    mark_frame (by omega) (by omega),← hw,← hc,add_sub_add_comm,
    ← repair_sub,← sub_mul,diag_sub,map_sub]
  rw [repair,eval_mul,eval_equal hw,zero_mul,mul_zero,map_zero,zero_mul,add_zero]

theorem frame_step (p : List RTree) (hw : w.order < x.order-j) (ho : x.order=y.order)
    (hc : markAt x j - markAt y j =
      PowerSeries.coeff j (kernel p * diag (geom x.P-geom y.P)) + F * G)
    (hf : F.eval 1 = 0) :
    markAt (link w x) (w.order+j) - markAt (link w y) (w.order+j) =
      PowerSeries.coeff (w.order+j) (kernel (w::p) *
        diag (geom (link w x).P - geom (link w y).P)) +
          (geom w.P * F) * G := by
  rw [mark_frame hw (by omega),mark_frame (by omega) (by omega),add_sub_add_comm,
    ← repair_sub,← mul_sub,hc,mul_add,repair_add,← map_sub,← diag_sub,
    P_link,P_link,map_mul geom,map_mul geom,← mul_sub,geom_sub ho,kernel_step,add_assoc]
  rw [show repair (w.order+j) (geom w.P * (F * G)) = geom w.P * F * G by
    rw [repair,eval_mul,eval_mul,hf,zero_mul,mul_zero,mul_zero,map_zero,zero_mul,add_zero,
      mul_assoc]]

theorem host (p : List RTree) (hw : w.order=z.order) (ho : x.order=y.order)
    (hh : span p + w.order < x.order-j) (hc : markAt x j = markAt y j) :
    markAt (Path.plug p (link w x)) (span p + w.order + j) -
      markAt (Path.plug p (link z y)) (span p + w.order + j) =
    PowerSeries.coeff (span p + w.order + j) (kernel p *
      diag (geom (Path.plug p (link w x)).P - geom (Path.plug p (link z y)).P)) +
        (geom (off p) * (geom w.P - geom z.P)) * markAt x j := by
  induction p with
  | nil =>
    simp only [Path.plug,span,zero_add,off,map_one,one_mul,kernel] at hh ⊢
    exact frame_initial hw ho hh hc
  | cons v p ih =>
    rw [span] at hh
    rw [span,Path.plug,Path.plug,off,map_mul geom,add_assoc v.order,add_assoc v.order,
      mul_assoc (geom v.P)]
    refine frame_step p ?_ ?_ (ih (by omega)) ?_
    · rw [order_plug,order_link]; omega
    · rw [order_plug,order_plug,order_link,order_link,ho,hw]
    rw [eval_mul,eval_equal hw,mul_zero]

end Conv

namespace Conv

def tail (k : ℕ) (F : Series) : Rows :=
  PowerSeries.mk fun i => PowerSeries.coeff (k+i) (diag F)

theorem tail_coeff (k : ℕ) (F : Series) (i : ℕ) :
    PowerSeries.coeff i (tail k F) = C (F.coeff (k+i)) * X^(k+i) := by
  rw [tail,PowerSeries.coeff_mk,diag_coeff]

theorem tail_mul (K : Rows) (hj : X^k ∣ F) (j : ℕ) :
    PowerSeries.coeff (k+j) (K * diag F) = PowerSeries.coeff j (K * tail k F) := by
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_subset (s₁ := range (j+1)) (range_mono (by omega : j+1 ≤ k+j+1))]
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [tail,PowerSeries.coeff_mk,show k+j-i=k+(j-i) by omega]
  intro i hi hn
  simp only [mem_range] at hi hn
  rw [diag_coeff,X_pow_dvd_iff.mp hj _ (by omega),map_zero,zero_mul,mul_zero]

def totals : Rows := PowerSeries.mk fun _ => 1

theorem totals_mul (K : Rows) (n : ℕ) :
    PowerSeries.coeff n (totals*K) = ∑ i ∈ range (n+1), PowerSeries.coeff i K := by
  rw [mul_comm,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [totals]

theorem tail_totals (hj : X^k ∣ F) (n : ℕ) :
    Close (k+n+1) (PowerSeries.coeff n (totals*tail k F)) F := by
  refine Close.of_coeff fun i hi => ?_
  rw [totals_mul,finsetSum_coeff]
  by_cases he : i < k
  · rw [X_pow_dvd_iff.mp hj _ he]
    exact sum_eq_zero fun _ _ => by rw [tail_coeff,coeff_C_mul_X_pow,ite_eq_right (by omega)]
  rw [sum_eq_single_of_mem (i-k) (mem_range.mpr (by omega))]
  · rw [tail_coeff,coeff_C_mul_X_pow,show k+(i-k)=i by omega,ite_eq_left rfl]
  exact fun j _ hne => by rw [tail_coeff,coeff_C_mul_X_pow,ite_eq_right (by omega)]

end Conv

end StanleyM3.Disjoint
