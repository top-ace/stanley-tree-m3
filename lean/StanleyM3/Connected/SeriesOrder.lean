module
public import StanleyM3.Connected.SeriesRoots

/-! Orders of branch evaluations in the size parameter. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree
variable {n m : ℕ} {z w : Ser} {x y : RTree}

theorem order_congr (hw : w.order = (n:ℕ∞))
    (h : ((n+1 : ℕ) : ℕ∞) ≤ (z-w).order) : z.order = (n:ℕ∞) := by
  have hl : w.order < (z-w).order := by
    rw [hw]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) h
  have e := PowerSeries.order_add_of_order_ne (z-w) w hl.ne'
  rwa [sub_add_cancel,inf_eq_right.mpr hl.le,hw] at e

theorem order_sub_ge (h : (n:ℕ∞) ≤ z.order) (k : (n:ℕ∞) ≤ w.order) :
    (n:ℕ∞) ≤ (z-w).order := by
  rw [sub_eq_add_neg]
  apply le_trans _ (PowerSeries.min_order_le_order_add _ _)
  rw [PowerSeries.order_neg]
  exact le_min h k

theorem step_zero (x : RTree) :
    rootStep x 0 = -PowerSeries.X^x.order := by rw [rootStep,sample_zero_S]

theorem step_order (x : RTree) : (rootStep x 0).order = (x.order : ℕ∞) := by
  rw [step_zero,PowerSeries.order_neg,PowerSeries.order_X_pow]

theorem zeta_order_ge (x : RTree) (hn : n ≤ x.order) :
    (n:ℕ∞) ≤ (zeta x).order := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := rootStep_contract x (z := zeta x) (w := 0)
      (n := n) (by rw [sub_zero]; exact ih (by omega))
    rw [← zeta_fixed] at hd
    have hm := PowerSeries.min_order_le_order_add (zeta x - rootStep x 0) (rootStep x 0)
    rw [sub_add_cancel,step_order] at hm
    exact le_trans (le_min hd (by exact_mod_cast hn)) hm

/-- The first term is -y^|x|. -/
theorem zeta_leading (x : RTree) :
    ((x.order+1 : ℕ) : ℕ∞) ≤ (zeta x + PowerSeries.X ^ x.order).order := by
  have h := rootStep_contract x (z := zeta x) (w := 0)
    (n := x.order) (by rw [sub_zero]; exact zeta_order_ge x le_rfl)
  rwa [← zeta_fixed,step_zero,sub_neg_eq_add] at h

theorem zeta_order (x : RTree) : (zeta x).order = (x.order : ℕ∞) := by
  apply order_congr (step_order x)
  rw [step_zero,sub_neg_eq_add]
  exact zeta_leading x

theorem sample_order_of_difference (x : RTree) (h : (z-zeta x).order = (n:ℕ∞)) :
    (sample z (branch x)).order = (n:ℕ∞) := by
  apply order_congr h
  have ht := rootStep_contract x (n := n) h.ge
  rw [← zeta_fixed,rootStep] at ht
  rw [sample_branch,show z + sample z (S x) - (z - zeta x) =
      -(-sample z (S x) - zeta x) by ring,PowerSeries.order_neg]
  exact ht

theorem sample_larger (h : x.order < y.order) :
    (sample (zeta x) (branch y)).order = (x.order : ℕ∞) := by
  apply sample_order_of_difference
  rw [sub_eq_add_neg,PowerSeries.order_add_of_order_ne _ _ (by
    rw [PowerSeries.order_neg,zeta_order,zeta_order]; exact_mod_cast h.ne),
    PowerSeries.order_neg,zeta_order,zeta_order,inf_eq_left.mpr (by exact_mod_cast h.le)]

theorem sample_smaller (h : y.order < x.order) :
    (sample (zeta x) (branch y)).order = (y.order : ℕ∞) := by
  apply sample_order_of_difference
  rw [sub_eq_add_neg,PowerSeries.order_add_of_order_ne _ _ (by
    rw [PowerSeries.order_neg,zeta_order,zeta_order]; exact_mod_cast h.ne'),
    PowerSeries.order_neg,zeta_order,zeta_order,inf_eq_right.mpr (by exact_mod_cast h.le)]

theorem sample_product_order (s : Multiset RTree) (z : Ser) (f : RTree → ℕ)
    (hf : ∀ y ∈ s, (sample z (branch y)).order = (f y : ℕ∞)) :
    (sample z (branchProduct s)).order = ((s.map f).sum : ℕ∞) := by
  induction s using Multiset.induction_on with
  | empty => simp [branchProduct]
  | @cons y s ih =>
    rw [show branchProduct (y ::ₘ s) = branch y * branchProduct s by simp [branchProduct],
      map_mul,PowerSeries.order_mul,hf y (Multiset.mem_cons_self ..),
      ih (fun a ha => hf a (Multiset.mem_cons_of_mem ha)),Multiset.map_cons,Multiset.sum_cons,
      Nat.cast_add]

theorem sample_product_zero {s : Multiset RTree} (hx : x ∈ s) :
    sample (zeta x) (branchProduct s) = 0 := by
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [branchProduct,Multiset.map_cons,Multiset.prod_cons,map_mul,zeta_root,zero_mul]

end StanleyM3.Connected

