module
public import StanleyM3.Pairing.Defect

/-! Separate the new summand Q_V from the convolution kernel.
All the remaining summands are common coefficients multiplying
admissible earlier columns. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open scoped Classical
variable {t e : ℕ}

def oldKernel (x : RTree) (j : ℕ) := K x j - (upper x j).Q

def middle (x : RTree) (j : ℕ) :=
  ∑ i ∈ Ico 1 j, K x (j-i) * label i x

def oldPart (x : RTree) (j : ℕ) := oldKernel x j + middle x j

def newMark (j t : ℕ) (x : RTree) :=
  (upper x j).Q - initial (upper x j).P t + label j x

theorem kernel_split (hp : Present x j) (hj : 0 < j) :
    oldKernel x j = ∑ i ∈ Ico 1 j, summand x j i := by
  rw [oldKernel,K_pos _ hj,
    ← add_sum_erase _ _ (mem_Icc.mpr (show 1 ≤ j ∧ j ≤ j from ⟨hj,le_rfl⟩))]
  have he : (Icc 1 j).erase j = Ico 1 j := by
    ext d
    rw [mem_erase,mem_Icc,mem_Ico]
    omega
  rw [he,summand,ite_eq_left hp,Nat.sub_self,invLayer_zero,mul_one,add_sub_cancel_left]

theorem E_split (x : RTree) (hj : 0 < j) (hb : 2*j < x.order) :
    E x j = oldPart x j + (upper x j).Q + label j x := by
  rw [convolution _ hb,sum_range_succ,sum_range_eq_add_Ico _ hj,
    Nat.sub_zero,P_zero,mul_one,Nat.sub_self,K_zero,one_mul,oldPart,oldKernel,middle]
  unfold label
  ring

namespace Defect
variable (w : Defect a m s k j b t l h u)
include w

theorem jpos : 0 < j := w.positive.trans w.later

theorem tj : t < j := lt_of_lt_of_le w.shortSegment (Nat.sub_le ..)

theorem same (hx : x ∈ l+h) (hy : y ∈ l+h) : SameThrough x y (j-1) :=
  w.commonBefore.same hx hy ((w.maximal x hx).trans (w.maximal y hy).symm)

theorem kernel_same (hx : x ∈ l+h) (hy : y ∈ l+h) :
    oldKernel x j = oldKernel y j := by
  rw [kernel_split (w.present hx) w.jpos,kernel_split (w.present hy) w.jpos]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hp,hl⟩ := mem_Ico.mp hi
  have hd : i ≤ j-1 := by omega
  have hs := w.same hx hy
  by_cases hxi : Present x i
  · rw [summand,summand,ite_eq_left hxi,ite_eq_left ((hs.present i hd).mp hxi),
      hs.upper i hd hp hxi,hs.product_eq hd (by rw [w.maximal x hx];have := w.half;omega)]
  rw [summand,summand,ite_eq_right hxi,ite_eq_right (mt (hs.present i hd).mpr hxi)]

theorem middle_eq (hx : x ∈ l+h) (hy : y ∈ l+h) :
    middle y j = ∑ i ∈ Ico 1 j, K x (j-i) * label i y := by
  apply sum_congr rfl
  intro i hi
  have hp := mem_Ico.mp hi
  rw [(w.same hx hy).K_eq (show j-i ≤ j-1 by omega)
    (by rw [w.maximal x hx]; have := w.half; omega)]

theorem old_agree (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree k (oldPart x j) (oldPart y j) := by
  rw [oldPart,oldPart,w.kernel_same hx hy,w.middle_eq hx hy]
  apply (Agree.refl k _).add
  apply agree_sum
  intro i hi
  apply (Agree.refl k _).mul
  by_cases h : i < k
  · rw [show label i x = label i y from w.failure.prefix _ h _ hx _ hy]
    exact Agree.refl _ _
  exact fun n hn => (upper_low x (show n < i by omega)).trans (upper_low y (by omega)).symm

theorem E_diff (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i < k) :
    layer (E x j) i-layer (E y j) i = upperLayer j i x-upperLayer j i y := by
  have hij := hi.trans w.later
  rw [E_split _ w.jpos (w.half.trans_eq (w.maximal x hx).symm),
    E_split _ w.jpos (w.half.trans_eq (w.maximal y hy).symm),
    Connected.layer_add,Connected.layer_add,Connected.layer_add,Connected.layer_add,
    w.old_agree hx hy i hi,label,label,upper_low _ hij,upper_low _ hij,
    truncate_Q (upper x j) i (by rw [(w.present hx).upper_order w.jpos]; omega),
    truncate_Q (upper y j) i (by rw [(w.present hy).upper_order w.jpos]; omega),
    add_zero,add_zero,add_sub_add_left_eq_sub]
  rfl

theorem paid_stage (hi : i ≤ k) (ht : i ≤ t) :
    Stage a m s k j (k-i) l h u := by
  refine ⟨w.toGamma,w.later.le,w.half,Nat.sub_le ..,w.commonBefore,?_⟩
  intro x hx y hy d hd
  rw [Nat.sub_sub_self hi] at hd
  rw [slope,slope,← E_eq (w.maximal x hx),← E_eq (w.maximal y hy),← sub_eq_zero,
    w.E_diff hy hx (by omega),w.initialSame d (by omega) y hy x hx,sub_self]

end Defect
end StanleyM3.Pairing

