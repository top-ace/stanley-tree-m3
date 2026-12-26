module
public import StanleyM3.Pairing.PencilIdentity

/-! Initial weight sums and the common part removed at degree k. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {e : ℕ}

def initial (F : R) (n : ℕ) := ∑ i ∈ range n, layer F i

theorem initial_layer (F : R) (n i : ℕ) :
    layer (initial F n) i = if i < n then layer F i else 0 := by
  rw [initial,layer_sum]
  split
  · next h =>
    rw [sum_eq_single_of_mem i (mem_range.mpr h),layer_pure_eq (layer_pure F i)]
    exact fun j _ hj => layer_pure_zero (layer_pure _ _) hj.symm
  apply sum_eq_zero
  intro j hj
  have := mem_range.mp hj
  exact layer_pure_zero (layer_pure _ _) (by omega)

theorem initial_low (F : R) (h : n ≤ L+1) : Low L (initial F n) :=
  Low.sum (fun i hi => low_layer _ (by have := mem_range.mp hi; omega))

theorem initial_degree (F : R) (h : n ≤ L+1) : (wt (initial F n)).natDegree ≤ L := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact (initial_layer F n i).trans (ite_eq_right (by omega))

theorem initial_common (g : Gamma a m s k l h u) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    initial x.P k = initial y.P k :=
  sum_congr rfl fun _ hi => g.failure.prefix _ (mem_range.mp hi) x hx y hy

theorem initial_const (x : RTree) (hk : 0 < k) : layer (initial x.P k) 0 = 1 := by
  rw [initial_layer,ite_eq_left hk,P_zero]

theorem shifted_prefix {n : ℕ} (hn : n < x.order) :
    WeightAt (x.Q - initial x.P n) n (label n x) := by
  have ht (i : ℕ) (hi : i ≤ n) : layer x.Q i = layer x.P i :=
    truncate_Q x i (by omega)
  constructor
  · apply agree_zero.mpr
    intro i hi
    rw [StanleyM3.Path.layer_sub,ht _ hi.le,initial_layer,ite_eq_left hi,sub_self]
  rw [StanleyM3.Path.layer_sub,ht _ le_rfl,initial_layer,ite_eq_right (lt_irrefl _),sub_zero]
  rfl

theorem Stage.initial_slope (w : Stage a m s k L e l h u) (hn : n ≤ L+1)
    (he : n ≤ L ∨ e = 0) (hu : CommonUpper (l+h) (n-1)) :
    Supports a L e (l+h) (fun z => initial z.P n) := by
  apply Supports.sum (f := label)
  intro i hi
  have ht := mem_range.mp hi
  exact w.coordinate (by omega) (by omega) (fun t h => hu t (by omega))

theorem Stage.prefix_column (w : Stage a m s k L e l h u) :
    Supports a L e (l+h) (fun z => initial z.P k) := by
  obtain ⟨x,hx⟩ := w.exists_left
  apply (w.constant (initial_low x.P (by have := w.cover; omega : k ≤ L+1))).congr
  exact fun _ hy => initial_common w.toGamma (Multiset.mem_add.mpr (.inl hx)) hy

end StanleyM3.Pairing

