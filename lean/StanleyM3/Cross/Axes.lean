module
public import StanleyM3.Cross.BlockMoment

/-! Lower moments give two directions for a new slope: its paired
difference is parallel to the label differences, and its paired sum is
affine in the first slopes. -/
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

theorem trans_product {A B C : R} (he : Agree n A B) (hc : Agree d C 0) :
    Agree (n+d) (A*C) (B*C) := by
  rw [← agree_sub,← sub_mul]
  exact (agree_sub.mpr he).vanish_mul hc

theorem through_product {A B C D : R} (h₁ : Agree (n+d) (A*C) (B*D))
    (h₂ : Agree (n+d+d) (D*F) (C*G)) (hc : Starts d C) (hf : Agree d F 0)
    (hb : Agree 0 B 0) : Agree (n+d) (A*F) (B*G) := by
  have hh := trans_product h₁ hf
  have ht := trans_product h₂ hb
  rw [add_zero] at ht
  rw [mul_right_comm A,mul_assoc B] at hh
  rw [mul_comm _ B,mul_comm _ B,← mul_assoc B C,mul_right_comm B C] at ht
  rw [← agree_sub]
  apply cancel_weight hc
  rw [sub_mul,agree_sub]
  exact hh.trans ht

variable (z : Alternate a m s c k w H l h u v x y)
include z

theorem Alternate.short : 2*H < k := by
  obtain ⟨d,W,P,f⟩ := z.frames
  exact (f.double_height z).trans_le (by have := f.length;omega)

theorem Alternate.bal_jump (b : Fin m) :
    Bal H (k+H) 1 (nodeAt a k x b) (jump k x y) := by
  intro j hj
  exact (z.linear_power b (j:=j) (by omega)).mono (by have := z.short;omega)

theorem Alternate.node_start (hne : b ≠ i) : Starts H (nodeAt a k x b i) :=
  ⟨(z.nodes_at b i).low,(z.nodes_at b i).value.trans_ne (z.point_ne hne)⟩

theorem Alternate.B_diff (b i : Fin m) (g : Column a k r J l h) (h₀ : r=a-k → J=H) :
    Agree (J+k+H) (spread x y (Bcol x b r) i * jump k x y b)
      (jump k x y i * spread x y (Bcol x b r) b) :=
  ((z.bal_B b g h₀).weaken (show J+H ≤ J+(k-H) by have := z.short;omega) le_rfl).linear
    (z.bal_jump b) (z.nodes_at b) (z.points_injective b) (z.B_low b b g).1 (z.jump_start b).1 i

theorem Alternate.B_sum (b i t : Fin m) (g : Column a k r J l h) (h₀ : r=a-k → J=H) :
    Agree (J+k) ((both x y (Bcol x b r) i - both x y (Bcol x b r) b)*nodeAt a k x b t)
      ((both x y (Bcol x b r) t - both x y (Bcol x b r) b)*nodeAt a k x b i) := by
  have hb := (z.bal_T b).cross (z.bal_B b g h₀) (z.nodes_at b) (z.points_injective b)
    (z.T_start b b) (z.B_low b b g).1 (z.T_sum b) (z.bal_TT b) (z.bal_TB b g h₀)
  have he := (z.bal_T b).affine hb (z.nodes_at b) (z.points_injective b) (z.T_start b)
    (fun i => (z.B_low b i g).2) (node_zero a k x b) t i
  rwa [show J+(k-H)+H=J+k by have := z.hlt;omega] at he


theorem Alternate.B_affine (b i t : Fin m) (g : Column a k r 0 l h) (h₀ : r ≠ a-k) :
    Agree (H+H) ((both x y (Bcol x b r) i - both x y (Bcol x b r) b)*points k H x b t)
      ((both x y (Bcol x b r) t - both x y (Bcol x b r) b)*points k H x b i) := by
  by_cases ht : b=t
  · subst t
    rw [sub_self,points_zero,mul_zero,zero_mul]
    exact Agree.refl _ _
  have hk := z.short
  exact through_product (n:=H)
    ((z.B_sum b i t g (fun e => (h₀ e).elim)).mono (by omega)) ((z.node_ratio b i t).mono (by omega))
    (z.node_start ht) (Pairing.weight_pure (points_pure k H x b t)).low (fun _ h => by omega)

theorem Alternate.B_right (b i t : Fin m) (g : Column a k r H l h) (h₀ : r ≠ a-k)
    (hpair : ∀ j, Agree k (slope r (x j)) (slope r (y j))) :
    Agree (k+H) ((slope r (x b)-slope r (x i))*nodeAt a k x b t)
      ((slope r (x b)-slope r (x t))*nodeAt a k x b i) := by
  have hs (j) : Agree k (both x y (Bcol x b r) j - both x y (Bcol x b r) b)
      (2 • (slope r (x b)-slope r (x j))) := by
    have h (i) : Agree k (both x y (Bcol x b r) i) (2 • (slope r (x b)-slope r (x i))) := by
      rw [both,Bcol,grad,grad,two_smul]
      exact (Agree.refl _ _).add ((Agree.refl _ _).sub (hpair i).symm)
    simpa only [sub_self,smul_zero,sub_zero] using (h j).sub (h b)
  have hv := z.B_sum b i t g (fun h => (h₀ h).elim)
  rw [add_comm H k] at hv
  have hw := (trans_product (hs i).symm (z.nodes_at b t).low).trans
    (hv.trans (trans_product (hs t) (z.nodes_at b i).low))
  rw [smul_mul_assoc,smul_mul_assoc] at hw
  exact hw.cancel_smul (by decide)

end StanleyM3.Cross
