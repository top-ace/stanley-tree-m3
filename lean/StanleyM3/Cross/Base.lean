module
public import StanleyM3.Cross.InverseCut

/-! Notation for the paired branch. The diagonal jump is the full
attachment difference. Off-diagonal contacts are measured on the
original slopes. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

def heights (k : ℕ) (x : Fin m → RTree) (i j : Fin m) := contact k (x i) (x j)
def orders (x y : Fin m → RTree) (i : Fin m) := rho (x i) (y i)
def deltaQ (x y : Fin m → RTree) (i : Fin m) := (x i).Q - (y i).Q
def sumQ (x y : Fin m → RTree) (i : Fin m) := (x i).Q + (y i).Q
def top (a k : ℕ) (x : Fin m → RTree) (i : Fin m) := slope (a-k) (x i)

variable (g : Opening a m s c k w H l h u v x y)
include g

theorem Opening.cancel_small : u = v :=
  (same_window g.toMixed g.paired g.account' g.same).1

theorem Opening.core_low : Agree ((m-1)*a+s+1) (core l h) 0 :=
  agree_sub.mpr (g.cancel g.cancel_small).2

theorem Opening.roomy : m*k+s+2 ≤ w :=
  (same_window g.toMixed g.paired g.account' g.same).2

theorem Opening.order_bounds (i : Fin m) :
    k+s+m+1 ≤ orders x y i ∧ orders x y i+(m-1)*k < a :=
  same_diagonal g.toMixed g.paired g.account' g.same i

theorem Opening.diagonal (i : Fin m) : Starts (orders x y i) (deltaQ x y i) := by
  have hh := (rho_start (g.left_order i) (g.right_order i)
    (g.separate (g.paired.mem_left i) (g.paired.mem_right i))).neg
  rw [tailQ,tailQ,g.left_order,g.right_order,sub_sub_sub_cancel_right,neg_sub] at hh
  exact hh

theorem Opening.paired_slope (i : Fin m) : slope (a-k) (y i) = top a k x i :=
  same_slopes g.toMixed g.paired g.same i

theorem Opening.diagonal_low (i : Fin m) : Agree (orders x y i) (x i).P (y i).P := by
  have hm := (g.order_bounds i).2
  have hp := (g.diagonal i).1
  exact ((truncate_Q (x i)).symm.mono (by rw [g.left_order];omega)).trans
    ((agree_sub.mp hp).trans ((truncate_Q (y i)).mono (by rw [g.right_order];omega)))

theorem Opening.top_contact {i j : Fin m} (hn : i ≠ j) :
    Starts (heights k x i j) (top a k x i - top a k x j) := by
  have hv := g.paired.unique.ne hn.symm
  have hs := gamma_start (k:=k) (x:=x i) (y:=x j) hv
  apply hs.neg.congr
  rw [neg_sub]
  intro n h
  have hh := g.contact_lt (g.left_mem i) (g.left_mem j) hv
  rw [top,top,g.slope_layer (g.left_mem j) (g.left_mem i) (by omega),layer_sub]
  rfl

theorem Opening.between {i j : Fin m} (hn : i ≠ j) :
    H ≤ heights k x i j ∧ heights k x i j < k :=
  ⟨g.least i j hn,g.contact_lt (g.left_mem i) (g.left_mem j) (g.paired.unique.ne hn.symm)⟩

theorem Opening.free_cost : Pairing.CostLow (price a k 0) w (core l h) := by
  rw [Pairing.CostLow,← rate_price (cut_core g.toPair)]
  exact g.account'.big

theorem Opening.high_mark : a < 2*(a-k) := by have := g.half;omega

theorem Opening.linear_z (i : Fin m) : pderiv (a-k) (top a k x i) = 0 :=
  slope_const (g.left_order i) g.high_mark

theorem Opening.rho_uniform (i j : Fin m) : Agree k (x i).Q (y j).Q :=
  g.failure.prefix.qagree g.toPair (by have := g.half;omega) (g.left_mem i) (g.right_mem j)

end StanleyM3.Cross
