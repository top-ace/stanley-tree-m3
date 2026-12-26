module
public import StanleyM3.Cross.Lift

/-! Highest mark degree and the two low lifts. Pairing the slopes kills
every derivative of total order m in the equal-label case. -/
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

variable {n r d : ℕ}

theorem pd_part {D : ℕ → ℕ} (h : D r = 0) (n w : ℕ) (F : R) :
    pd r n (part D w F) = part D w (pd r n F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pd_succ,ih,pd_succ,part,Pairing.cost_partial,h,ite_eq_left (Nat.zero_le w),Nat.sub_zero];rfl

theorem pd_pow (r n : ℕ) : pd r n (p r ^ n) = (n.factorial:R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change pd r n (pderiv r (p r ^ (n+1))) = _
    rw [MvPolynomial.pderiv_pow,p,pderiv_X_self,mul_one,Nat.add_sub_cancel,
      pd_const_mul (by simp),ih,Nat.factorial_succ,Nat.cast_mul]

theorem pd_higher (r n : ℕ) : pd r (n+1) (p r ^ n) = 0 := by
  rw [pd_succ,pd_pow]
  simp

theorem pd_cancel (hr : r ≠ a) (hA : pderiv r A = 0) (hm : 0 < m) :
    pd r m (-(A*p r^(m-1)*p a) - A*p r^(m-1)*p r) = -(A*m.factorial) := by
  rw [show -(A*p r^(m-1)*p a) = (-A*p a)*p r^(m-1) by ring,
    mul_assoc A _ (p r),← pow_succ,Nat.sub_add_cancel hm,pd_sub,
    pd_const_mul (show pderiv r (-A*p a) = 0 by
      rw [pderiv_mul,map_neg,hA,p,pderiv_X_of_ne hr.symm];simp),pd_const_mul hA,
    pd_pow,show pd r m (p r^(m-1)) = 0 from
      by simpa only [Nat.sub_add_cancel hm] using pd_higher r (m-1),mul_zero,zero_sub]

theorem same_slopes (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
    (ht : Same k x y) (i : Fin m) : slope (a-k) (y i) = slope (a-k) (x i) := by
  have hs := q.slope_sub (x:=x i) (y:=y i) (by simp [p₀.mem_left i]) (by simp [p₀.mem_right i])
  rw [p₀.same,ht i,sub_self,sub_self,add_zero] at hs
  exact sub_eq_zero.mp hs

theorem no_top (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
    (ht : Same k x y) (hd : d+n=m) : mix a (a-k) d n (core l h) = 0 := by
  have hb : a < 2*(a-k) := by have := q.half;omega
  rw [core,mix_sub,mix_top q.left hb (hd.trans q.lenL.symm),
    mix_top q.right hb (hd.trans q.lenR.symm),sel,sel,← p₀.left,← p₀.right,
    Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,same_slopes q p₀ ht,sub_self]

theorem same_large (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
    (b : Book a m s k l h u v (rate a k) w 1 0) (ht : Same k x y) : (m-1)*k < w := by
  by_contra! hw
  have hm : 0 < m := by have := q.three;omega
  let i : Fin m := ⟨0,hm⟩
  have hh := congrArg (pd (a-k) m) (lift_low_same q p₀ b i (ht i) hw)
  have hz : pd (a-k) m (core l h) = 0 := no_top q p₀ ht (d:=0) (by omega)
  rw [headTerm,pd_part b.free.z,hz,show part (rate a k) w 0 = 0 by simp [part],
    pd_cancel (show a-k ≠ a by have := q.positive; have := q.half;omega) (lead_pd q p₀ i) hm] at hh
  exact neg_ne_zero.mpr (mul_ne_zero (lead_ne q p₀ i)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) hh.symm

end StanleyM3.Cross
