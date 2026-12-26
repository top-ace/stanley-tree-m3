module
public import StanleyM3.Gamma.Cubic

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
def gapVec (k : ℕ) (x y : Fin m → RTree) (i : Fin m) := rem k (y i)-rem k (x i)
def joint (k : ℕ) (x y : Fin m → RTree) (i : Fin m) := rem k (y i)+rem k (x i)

namespace Frame
variable (p : Frame g x y q w)
include p

theorem sum_span (hi : i ≤ 2*k) : Span (pts k x) 1 (entries (joint k x y) i) := by
  have he : entries (joint k x y) i = sumRow k x y i := funext fun _ => (sum_entry _ _).symm
  rw [he];exact p.mean hi

theorem diff_span (hi : i < q+k) : Twisted (pts k x) 0 (entries (gapVec k x y) i) := by
  have he : entries (gapVec k x y) i = deltaRow k x y i := funext fun _ => (delta_entry _ _).symm
  rw [he];exact Twisted.prop (p.proportional hi)

theorem joint_low (i : Fin m) : Agree (k+1) (joint k x y i) 0 :=
  (rem_low (by rw [g.right _ (p.memR i)];have := g.short;omega)).vanish_add
    (rem_low (by rw [g.left _ (p.memL i)];have := g.short;omega))

theorem quadratic (hq : 2*q ≤ 3*k) : Span (pts k x) 2 (fun t => (alpha (pts k x) t)^2) := by
  let D := gapVec k x y
  let M := joint k x y
  have hd : ∀ v, Agree q (D v) 0 := fun v => (p.first_difference v).1
  have hL := cubic_linear p.joint_low (fun _ => p.sum_span) hd (fun _ => p.diff_span) hq
  obtain ⟨c,hc,hc'⟩ := p.principal
  apply Moments.poly_of_low_moments p.distinct
  intro r hr
  have he : 3*q+k*r ≤ w := by
    have := Nat.mul_le_mul_left k (show r+3 ≤ m-1 by omega)
    rw [Nat.mul_add,mul_comm k (m-1)] at this
    have := p.order
    omega
  have h₀ := p.through he (by decide : 2 ≤ 3) (by omega)
  let H := fun i => entry (3*q) (rem k (y i)^3-rem k (x i)^3)
  have hv : ∑ i, pts k x i^r * H i = 0 := by
    have hs := congrArg emb h₀
    rw [map_sum,map_zero] at hs
    refine Eq.trans (sum_congr rfl fun i _ => ?_) hs
    unfold H
    rw [power_entry,map_mul,map_pow];rfl
  have h₂ := hL.cancel p.distinct hr
  have h₃ (i) : entry q (D i) = alpha (pts k x) i * c := by
    rw [show entry q (D i) = deltaRow k x y q i from (delta_entry _ _).symm]
    exact hc' i
  apply mul_left_cancel₀ (pow_ne_zero 3 hc)
  rw [mul_zero]
  have hh₀ : 4 * (∑ i, pts k x i^r * H i) = 0 := by rw [hv,mul_zero]
  have hh : 3 * (∑ i, pts k x i^r * entry (3*q) (D i*M i^2)) = 0 := by
    change 3 * (∑ i, pts k x i^r * entries (fun v => D v*M v^2) (3*q) i) = 0
    rw [h₂,mul_zero]
  apply Eq.trans _ (show 4 * (∑ i, pts k x i^r * H i) - 3 * (∑ i, pts k x i^r * entry (3*q) (D i*M i^2)) = 0 by rw [hh₀,hh,sub_zero])
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h' : 4 * H i = 3 * entry (3*q) (D i*M i^2) + (alpha (pts k x) i*c)^3 := by
    rw [← h₃ i]
    exact cubic_entry (hd i)
  linear_combination -(pts k x i)^r * h'

/-- All three moment comparisons, including the endpoint 2q = 3k. -/
theorem gamom :
    (∀ i < q+k, ∃ c : Fr, ∀ j, deltaRow k x y i j = alpha (pts k x) j*c) ∧
    (∀ n ≤ 2*k, Span (pts k x) 1 (sumRow k x y n)) ∧
    (2*q ≤ 3*k → Span (pts k x) 2 (fun t => (alpha (pts k x) t)^2)) :=
  ⟨fun _ => p.proportional,fun _ => p.mean,p.quadratic⟩

end Frame

end StanleyM3.Gamma
