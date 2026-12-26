module
public import StanleyM3.Obstruction.TopMoment

/-! First and second derivatives of the matched powers. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open MvPolynomial (pderiv pderiv_mul pderiv_pow)
open Moments (power)
variable {g : Candidates}

namespace Candidates
variable (g : Candidates)

def cell (f : RTree → ℚ) (σ : Bool) (i : Fin g.m) := sc (f (g.branch σ i))
def L (f : RTree → ℚ) := g.weighted (g.cell f)
def pdiff (j : ℕ) := power (g.roots false) j - power (g.roots true) j

theorem L_add (f h : RTree → ℚ) : g.L (fun x => f x + h x) = g.L f + g.L h := by
  simp only [L,weighted,cell,sc,map_add,add_mul,sum_add_distrib]
  ring

theorem L_sub (f h : RTree → ℚ) : g.L (fun x => f x - h x) = g.L f - g.L h := by
  simp only [L,weighted,cell,sc,map_sub,sub_mul,sum_sub_distrib]
  ring

theorem L_scale (c : ℚ) (f : RTree → ℚ) : g.L (fun x => c * f x) = sc c * g.L f := by
  simp only [L,weighted,cell,sc,map_mul,mul_assoc,mul_sub,mul_sum]

theorem L_congr {f h : RTree → ℚ} (he : ∀ x ∈ g.B, f x = h x) : g.L f = g.L h := by
  have hh : g.cell f = g.cell h := by
    funext σ i
    rw [cell,cell,he _ (g.mem σ i)]
  rw [L,L,hh]

theorem moment_const (j : ℕ) (c : ℚ) : g.momentDiff (g.cell (fun _ => c)) j = sc c * g.pdiff j := by
  simp only [momentDiff,moment,cell,pdiff,power,mul_sub,mul_sum]

theorem pd_first (j : ℕ) :
    pderiv g.r (g.pdiff (j+1)) = -((j+1:ℕ):R) * g.momentDiff (g.cell (countsAt g.r)) j := by
  have he (σ : Bool) (i : Fin g.m) : pderiv g.r ((g.roots σ i)^(j+1)) =
      -((j+1:ℕ):R) * (g.cell (countsAt g.r) σ i * (g.roots σ i)^j) := by
    rw [pderiv_pow,Nat.add_sub_cancel]
    simp only [roots,map_neg,g.f_r,cell,last]
    ring
  simp only [pdiff,power,map_sub,map_sum,he,momentDiff,moment,mul_sub,mul_sum]

theorem pd_squared (j : ℕ) :
    pderiv g.r (g.momentDiff (g.cell (countsAt g.r)) (j+1)) =
      -((j+1:ℕ):R) * g.momentDiff (g.cell fun x => countsAt g.r x ^ 2) j := by
  have he (σ : Bool) (i : Fin g.m) :
      pderiv g.r (g.cell (countsAt g.r) σ i * (g.roots σ i)^(j+1)) =
      -((j+1:ℕ):R) * (g.cell (fun x => countsAt g.r x ^ 2) σ i * (g.roots σ i)^j) := by
    rw [pderiv_mul,pderiv_pow,Nat.add_sub_cancel]
    simp only [cell,scalar_pd,roots,map_neg,g.f_r,last,sc,map_pow]
    ring
  simp only [momentDiff,moment,map_sub,map_sum,he,mul_sub,mul_sum]

theorem pd_second (j : ℕ) :
    pderiv g.r (pderiv g.r (g.pdiff (j+2))) =
      ((j+2:ℕ):R) * (((j+1:ℕ):R) * g.momentDiff (g.cell fun x => countsAt g.r x ^ 2) j) := by
  rw [g.pd_first,pderiv_mul,g.pd_squared]
  have he (n : ℕ) : pderiv g.r (n:R) = 0 := by simp
  rw [map_neg,he,neg_zero,zero_mul,zero_add]
  ring

end Candidates

namespace Candidates.Run
variable {u : g.Run g.lastCost}

theorem vanishPower (ht : u.t = g.m) {j : ℕ} (hj : j < g.m) : g.pdiff j = 0 :=
  sub_eq_zero.mpr (commonPower ht hj)

theorem L_const (ht : u.t = g.m) (c : ℚ) : g.L (fun _ => c) = 0 := by
  have hm := g.n_add
  have hh (j) (hj : j < g.m) : g.momentDiff (g.cell (fun _ => c)) j = 0 := by
    rw [g.moment_const,vanishPower ht hj,mul_zero]
  rw [Candidates.L,reduce_moments ht (fun j hj => hh j (by omega)),hh _ (by omega)]

theorem L_last (ht : u.t = g.m) : g.L (countsAt g.r) = 0 := by
  have hm := g.n_add
  have hh (j : ℕ) (hj : j+1 < g.m) : g.momentDiff (g.cell (countsAt g.r)) j = 0 := by
    have he := g.pd_first j
    rw [vanishPower ht hj,map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left
      (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  rw [Candidates.L,reduce_moments ht (fun j hj => hh j (by omega)),hh _ (by omega)]

theorem L_squared (ht : u.t = g.m) :
    ((g.n+2:ℕ):R) * g.L (fun x => countsAt g.r x ^ 2) =
      -pderiv g.r (pderiv g.r u.S) := by
  have hm := g.n_add
  have hh (j : ℕ) (hj : j < g.n+1) :
      g.momentDiff (g.cell fun x => countsAt g.r x ^ 2) j = 0 := by
    have he := g.pd_second j
    rw [vanishPower ht (show j+2 < g.m by omega),map_zero,map_zero] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  rw [Candidates.L,reduce_moments ht hh]
  have he := g.pd_second (g.n+1)
  have ht' : g.pdiff g.m = -(g.m:R)*u.S := topPower ht
  have hp (n : ℕ) : pderiv g.r (n:R) = 0 := by simp
  rw [hm,ht',pderiv_mul,map_neg,hp,neg_zero,zero_mul,zero_add,pderiv_mul,map_neg,hp,
    neg_zero,zero_mul,zero_add,neg_mul,← mul_neg] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (show g.m ≠ 0 by omega)) he.symm

end Candidates.Run
end StanleyM3.Obstruction
