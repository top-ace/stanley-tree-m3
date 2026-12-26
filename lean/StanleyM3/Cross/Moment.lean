module
public import StanleyM3.Cross.Differentiate
public import StanleyM3.Pairing.Stage

/-! The scaled mixed moments, in the original grading. A power of a
centered slope of common precision L costs k−L, independently for two
arbitrary mutually exclusive columns. -/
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
variable {n L J r d e t q : ℕ} {z : RTree}

structure Column (a k r L : ℕ) (l h : Multiset RTree) : Prop where
  high : a < 2*r
  top : r < a
  paid : L ≤ k
  agree : ∀ x ∈ l+h, ∀ y ∈ l+h, Agree L (slope r x) (slope r y)

def charges (a k r d L J i : ℕ) :=
  if i=a then 0 else if i=r then k-L else if i=d then k-J else i

theorem paid_le (hr : a < 2*r) (hd : a < 2*d) (hk : 2*k < a) (L J i : ℕ) :
    charges a k r d L J i ≤ i := by
  unfold charges
  split_ifs <;> omega

theorem pay (hr : Column a k r L l h) (hd : Column a k d J l h)
    (hp : Pair a m s l h u v) (hf : Failure a (l+h) k) :
    CostLow (charges a k r d L J) (m*k) (core l h) := by
  have hk := hf.half
  have hr' := hr.high
  have hd' := hd.high
  have hr'' := hr.top
  have hd'' := hd.top
  apply power_precision hp (by simp [charges])
  intro x hx y hy
  have ho := hp.left x hx
  have ho' := hp.right y hy
  have hv : Agree k (tailQ y) (tailQ x) :=
    ((tail_prefix ho').mono (by omega)).trans
      ((hf.prefix.cross hx hy).symm.trans ((tail_prefix ho).symm.mono (by omega)))
  apply CostLow.of_high (a:=a) (L:=max (a-r) (a-d)) (agree_sub.mpr hv)
  · rw [map_sub]
    exact (natDegree_sub_le ..).trans (max_le ((Connected.tail_degree y).trans_eq ho')
      ((Connected.tail_degree x).trans_eq ho))
  · intro i hi
    unfold charges
    split_ifs <;> omega
  intro i hi
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  by_cases ha : i=a
  · subst i
    rw [map_sub,Pairing.tail_no_top ho',Pairing.tail_no_top ho,sub_zero]
    exact ⟨by omega,Agree.refl _ _⟩
  by_cases h₁ : i=r
  · subst i
    rw [map_sub,slope_tail ho' hr'',slope_tail ho hr'',agree_sub]
    refine ⟨by omega,(hr.agree y hy' x hx').mono ?_⟩
    rw [charges,ite_eq_right ha,ite_eq_left rfl]
    omega
  have hi' : i=d := by by_contra h; exact hi (by simp [charges,ha,h₁,h])
  subst i
  rw [map_sub,slope_tail ho' hd'',slope_tail ho hd'',agree_sub]
  refine ⟨by omega,(hd.agree y hy' x hx').mono ?_⟩
  rw [charges,ite_eq_right ha,ite_eq_right h₁,ite_eq_left rfl]
  omega

theorem moments (p₁ : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
    (hr : Column a k r L l h) (hd : Column a k d J l h) (he : d=r → J=L)
    (hz : z.order = a) (hi : q+t+e < m) :
    Agree ((m-(q+t+e))*k + (q*k + (e*J + t*L))) (sumDiff x y (fun w =>
      (centered z.Q w)^q * ((grad z d w)^e*(grad z r w)^t))) 0 := by
  have h₁ : charges a k r d L J r = k-L := by simp [charges,hr.top.ne]
  have h₂ : charges a k r d L J d = k-J := by
    by_cases h : d=r
    · rw [charges,ite_eq_right hd.top.ne,ite_eq_left h,he h]
    simp [charges,hd.top.ne,h]
  have hp := normal_moment p₁.toPair p₀ hz hr.high hd.high
    (by simp [charges]) (paid_le hr.high hd.high p₁.half L J)
    (pay hr hd p₁.toPair p₁.failure) hi
  rw [h₁,h₂] at hp
  convert hp using 1
  have hv := Nat.mul_le_mul_left e hd.paid
  have hw := Nat.mul_le_mul_left t hr.paid
  have hx := Nat.mul_le_mul_right k hi.le
  simp only [Nat.add_mul] at hx
  rw [Nat.sub_mul,Nat.add_mul,Nat.add_mul,Nat.mul_sub,Nat.mul_sub]
  omega

end StanleyM3.Cross
