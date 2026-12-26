module
public import StanleyM3.Cross.Power

/-! Differentiating the moment congruences directly in the two marks
replaces polarization. Mutual exclusion makes both slope columns constant
in these variables, including at the reference row. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

open Pairing (CostLow)
variable {n L r d e t p' b j : ℕ} {D : ℕ → ℕ} {f g z : RTree → R}

theorem drop_const (he : 0 < b) (h : CostLow D n ((b:R)*F)) : CostLow D n F := by
  apply cancel_cost (g := C (b:R)) (by rw [coeff_C_zero];exact Nat.cast_ne_zero.mpr he.ne')
  rw [mul_comm]
  simpa only [CostLow,map_mul,map_natCast] using h

theorem replace_power (p₀ : Aligned k l h x y)
    (hf : ∀ z ∈ l+h, pderiv r (f z) = g z)
    (hz : ∀ w ∈ l+h, pderiv r (z w) = 0)
    (h₀ : CostLow D n (sumDiff x y (fun i => (f i)^(j+1)*z i))) :
    CostLow D (n-D r) (sumDiff x y (fun i => (f i)^j*(g i*z i))) := by
  have ha (i : RTree) (hi : i ∈ l+h) :
      pderiv r (f i ^(j+1)*z i) = ((j+1:ℕ):R)*(f i^j*(g i*z i)) := by
    rw [pderiv_mul,MvPolynomial.pderiv_pow,Nat.add_sub_cancel,hf _ hi,hz _ hi]
    ring
  have hh := h₀.pd r
  apply drop_const (show 0 < j+1 by omega)
  unfold sumDiff at *
  rw [map_sub,map_sum,map_sum] at hh
  rw [mul_sub,mul_sum,mul_sum,← show (∑ i,pderiv r (f (x i)^(j+1)*z (x i))) =
      ∑ i, ((j+1:ℕ):R)*(f (x i)^j*(g (x i)*z (x i))) from
        sum_congr rfl fun i _ => ha _ (by simp [p₀.mem_left i]),
    ← show (∑ i,pderiv r (f (y i)^(j+1)*z (y i))) =
      ∑ i, ((j+1:ℕ):R)*(f (y i)^j*(g (y i)*z (y i))) from
        sum_congr rfl fun i _ => ha _ (by simp [p₀.mem_right i])]
  exact hh

theorem replace_many (p₀ : Aligned k l h x y)
    (hf : ∀ z ∈ l+h, pderiv r (f z) = g z)
    (hg : ∀ z ∈ l+h, pderiv r (g z) = 0)
    (hz : ∀ w ∈ l+h, pderiv r (z w) = 0)
    (h₀ : CostLow D n (sumDiff x y (fun i => (f i)^(j+t)*z i))) :
    CostLow D (n-t*D r) (sumDiff x y (fun i => (f i)^j*(g i^t*z i))) := by
  induction t generalizing j with
  | zero => simpa using h₀
  | succ t ih =>
    rw [show j + (t+1)=j+1+t by omega] at h₀
    have hh := replace_power (z:=fun i => g i^t*z i) p₀ hf (by
      intro i hi
      rw [pderiv_mul,MvPolynomial.pderiv_pow,hg i hi,hz i hi,mul_zero,
        zero_mul,mul_zero,zero_add]) (ih h₀)
    rw [Nat.succ_mul,← Nat.sub_sub]
    simpa only [pow_succ',mul_assoc] using hh

def grad (b : RTree) (r : ℕ) (z : RTree) := slope r b - slope r z

theorem grad_pd (b : RTree) (r : ℕ) (z : RTree) :
    pderiv r (centered b.Q z) = grad b r z := by rw [centered,map_sub];rfl

theorem grad_const {b z : RTree} (hb : b.order = a) (hz : z.order = a) (hr : a < r+d) (hd : 0 < d) :
    pderiv d (grad b r z) = 0 := by
  rw [grad,map_sub,Connected.pderiv_of_degree ((slope_bound hb r).trans_lt (by omega)),
    Connected.pderiv_of_degree ((slope_bound hz r).trans_lt (by omega)),sub_self]

theorem weighted_moment (q : Pair a m s l h u v) (p₀ : Aligned k l h x y)
    {z : RTree} (hz : z.order = a) (hr : a < 2*r) (hd : a < 2*d)
    (hx : D a = 0) (h₀ : CostLow D n (core l h)) (hj : j+t+e < m) :
    CostLow D (n-t*D r-e*D d) (sumDiff x y (fun w =>
      (centered z.Q w)^j * ((grad z d w)^e*(grad z r w)^t))) := by
  apply replace_many (g:=grad z d) (z:=fun i => grad z r i ^ t) p₀ (fun i _ => grad_pd z d i)
    (fun _ hi => grad_const hz (q.maximal _ hi) (by omega) (by omega))
    (fun i hi => by rw [MvPolynomial.pderiv_pow,grad_const hz (q.maximal _ hi)
      (show a < r+d by omega) (by omega),mul_zero])
  have h₁ := power_cost q p₀ hx h₀ z.Q (show j+e+t < m by omega)
  have h₂ := replace_many (z:=fun _ => 1) (g:=grad z r) (j:=j+e) (t:=t) (n:=n) (D:=D)
    p₀ (fun i _ => grad_pd z r i)
    (fun _ hi => grad_const hz (q.maximal _ hi) (by omega) (by omega))
    (fun _ _ => MvPolynomial.pderiv_one) (by simpa using h₁)
  simpa only [mul_one] using h₂

theorem normal_moment (q : Pair a m s l h u v) (p₀ : Aligned k l h x y)
    {z : RTree} (hz : z.order = a) (hr : a < 2*r) (hd : a < 2*d)
    (hx : D a = 0) (hl : ∀ i, D i ≤ i)
    (h₀ : CostLow D n (core l h)) (hj : j+t+e < m) :
    Agree (n-t*D r-e*D d) (sumDiff x y (fun w =>
      (centered z.Q w)^j * ((grad z d w)^e*(grad z r w)^t))) 0 :=
  (weighted_moment q p₀ hz hr hd hx h₀ hj).original hl

end StanleyM3.Cross
