module
public import StanleyM3.Cross.Improve

/-! Subtract the affine part of a paired direction by two anchored
linear combinations. This avoids denominators and remains valid even
when the new mark itself is not mutually exclusive with its copies. -/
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

open Pairing (Op)
variable {t : Fin m} {z : RTree}

structure PairedMark (a k r : ℕ) (x y : Fin m → RTree) : Prop
    extends Controlled a k r 0 x y where
  matched : ∀ i, slope r (x i)=slope r (y i)

def col (r : ℕ) (x : Fin m → RTree) (i : Fin m) := slope r (x i)

def residual (a k r : ℕ) (x : Fin m → RTree) (b t : Fin m) : Op :=
  (top a k x t-top a k x b) • relative a r (x b) -
    (col r x t-col r x b) • relative a (a-k) (x b)

theorem residual_row (ho : z.order=a) (x : Fin m → RTree) (b t : Fin m) (k r : ℕ) :
    residual a k r x b t z.Q =
      (slope r z-col r x b)*(top a k x t-top a k x b) -
      (col r x t-col r x b)*(slope (a-k) z-top a k x b) := by
  rw [residual,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,
    smul_eq_mul,relative_row ho,relative_row ho,col,col,top,top,mul_comm]

theorem residual_triangle (ho : ∀ j,(x j).order=a) (b t i : Fin m) (k r : ℕ) :
    residual a k r x b t (x i).Q = triangle (top a k x) (col r x) b t i :=
  residual_row (ho i) x b t k r

theorem relative_action (ho : z.order=a) (hr : k<r) :
    Action a (a-k) (relative a r z) :=
  (Action.atom ..).sub ((Action.atom ..).mul (fixed_slope ho hr).1 (fixed_slope ho hr).2)

theorem triangular_fixed (hL : ∀ i, pderiv n (top a k x i)=0)
    (hB : ∀ i, pderiv n (col r x i)=0) (b t i : Fin m) :
    pderiv n (triangle (top a k x) (col r x) b t i)=0 := by
  simp only [triangle,map_sub,pderiv_mul,hL,hB,sub_zero,mul_zero,zero_mul,add_zero]

variable (q : Opening a m s c k w H l h u v x y) (hr : PairedMark a k r x y)
include q hr

theorem PairedMark.joint (b t : Fin m) : Joint a k x y (residual a k r x b t) := by
  have h₁ (j) : pderiv a (top a k x j)=0 := (fixed_top (q.left_order j) q.half).1
  have h₂ (j) : pderiv (a-k) (top a k x j)=0 := q.linear_z j
  have h₃ (j) : pderiv a (col r x j)=0 := (fixed_slope (q.left_order j) hr.low).1
  have h₄ (j) : pderiv (a-k) (col r x j)=0 := (fixed_slope (q.left_order j) hr.low).2
  refine ⟨((relative_action (q.left_order b) hr.low).mul
    (by rw [map_sub,h₁,h₁,sub_zero]) (by rw [map_sub,h₂,h₂,sub_zero])).sub
    ((relative_action (q.left_order b) (show k<a-k by have := q.half;omega)).mul
      (by rw [map_sub,h₃,h₃,sub_zero]) (by rw [map_sub,h₄,h₄,sub_zero])),?_,?_,?_⟩
  · intro i
    rw [residual_row (q.left_order i),residual_row (q.right_order i),← hr.matched,
      q.paired_slope];rfl
  · intro i
    rw [residual_triangle q.left_order]
    exact triangular_fixed h₁ h₃ _ _ _
  intro i
  rw [residual_triangle q.left_order]
  exact triangular_fixed h₂ h₄ _ _ _

theorem PairedMark.attached (b t : Fin m) : Attached x k (residual a k r x b t) b 0 := by
  intro i hi
  rw [residual_triangle q.left_order,triangle,zero_add]
  have h₁ := (agree_sub.mpr (hr.bound i b hi)).vanish_left (top a k x t-top a k x b)
  have h₂ := (q.top_contact hi).1.vanish_right (col r x t-col r x b)
  simpa only [col,Nat.sub_zero,sub_zero] using h₁.sub h₂

omit hr in
theorem Opening.rel_low (hs : r ≤ a) (b : Fin m) :
    Agree ((m-2)*a+s+1) (relative a r (x b) (core l h)) 0 := by
  have he : (m-2)*a+a=(m-1)*a := by
    rw [← Nat.succ_mul,show (m-2).succ=m-1 by have := q.three;omega]
  rw [relative,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    Pairing.part_apply,Pairing.part_apply]
  have hh (j) (hj : j ≤ a) : Agree ((m-2)*a+s+1) (pderiv j (core l h)) 0 := by
    have hp := q.core_low.pd j
    rw [map_zero] at hp
    exact hp.mono (by omega)
  simpa only [sub_zero] using (hh _ hs).sub ((hh a le_rfl).vanish_right (slope r (x b)))

theorem PairedMark.low_delta (ht : t ≠ b) :
    Agree ((m-2)*a + (s+heights k x t b)+1) (residual a k r x b t (core l h)) 0 := by
  rw [residual,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  have h₁ := (q.top_contact ht).1.vanish_mul (q.rel_low hr.high b)
  have h₂ := (agree_sub.mpr (hr.bound t b ht)).vanish_mul (q.rel_low (Nat.sub_le a k) b)
  rw [Nat.sub_zero] at h₂
  simpa only [sub_zero,col,add_comm,add_left_comm,add_assoc] using h₁.sub h₂

theorem PairedMark.strong_minor (ht : t ≠ b) (hib : i ≠ b) (hit : i ≠ t) :
    Agree (s+heights k x t b+a+1-w+heights k x i b+heights k x i t)
      (triangle (top a k x) (col r x) b t i) 0 := by
  have hb : residual a k r x b t (x b).Q = 0 :=
    (residual_triangle q.left_order b t b k r).trans (triangle_zero ..).1
  have ht' : residual a k r x b t (x t).Q = 0 :=
    (residual_triangle q.left_order b t t k r).trans (triangle_zero ..).2
  rw [← residual_triangle q.left_order]
  exact (hr.joint q b t).improved q hb ht' ht (hr.low_delta q ht) (hr.attached q b t) hib hit

end StanleyM3.Cross
