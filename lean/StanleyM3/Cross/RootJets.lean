module
public import StanleyM3.Cross.Absorb

/-! The first two derivatives at the free root, normalized by powers of the leading slope gap. -/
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

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


open Pairing (CostLow)

def D1 (a j H g k : ℕ) (x y : Fin m → RTree) (b t : Fin m) : R :=
  (m-1:ℕ)*fixedS a j H g x b t*rowLead k x y b

def D2 (a j H g k : ℕ) (x y : Fin m → RTree) (b t : Fin m) : R :=
  (m-1:ℕ)*(m-2:ℕ)*fixedS a j H g x b t^2*rowLead k x y b

def restriction (a k n : ℕ) (F : R) :=
  subst a (-(1+p (a-k))) (part (freePrice a k) n F)

theorem Opening.restricted (q : Opening a m s c k w H l h u v x y) (b : Fin m)
    (hf : CostLow (freePrice a k) n F) :
    part (freePrice a k) n (subst a (-tailQ (x b)) F) = restriction a k n F := by
  apply eval_prefix (price_a ..) _ (q.price_Q b) hf
  rw [map_neg,map_add,map_one,cost_p,q.price_z,pow_zero,mul_one,map_neg,map_add,map_one]

theorem Opening.base_root (q : Opening a m s c k w H l h u v x y) (b : Fin m) :
    part (freePrice a k) w (subst a (-tailQ (x b)) (core l h)) =
      rowLead k x y b*p (a-k)^(m-1) := by
  rw [q.restricted b q.free_cost,restriction,part,freePrice,← rate_price (cut_core q.toPair)]
  simpa only [headTerm,part,ite_eq_left (q.same b),mul_one] using root_head q.toMixed q.paired q.account' b

include q

theorem Edge.fee2 : CostLow (freePrice a k) (w-(g+g))
    (pderiv (a-j) (pderiv (a-j) (core l h))) := by
  obtain ⟨b,t,hb,_⟩ := q.achieved
  obtain ⟨_,_,_,hB,_⟩ := q.costs hb
  exact q.recover_band t hB.dvd q.band2

theorem Edge.first_root (ht : t ≠ b) :
    fixedR a k H x b t * restriction a k (w-g) (pderiv (a-j) (core l h)) =
      D1 a j H g k x y b t*p (a-k)^(m-2) := by
  obtain ⟨A,_,hA,_,h₁,_⟩ := q.costs ht
  have he : restriction a k (w-g) (pderiv (a-j) (core l h)) = A :=
    (q.restricted b q.fee1).symm.trans hA.coeff
  have hm := q.three
  rw [q.base_root,show m-1=m-2+1 by omega,pow_succ] at h₁
  rw [he,D1,show m-1=m-2+1 by omega]
  apply mul_left_cancel₀ (zp (a-k)).ne_zero
  linear_combination h₁

theorem Edge.second_root (ht : t ≠ b) :
    fixedR a k H x b t^2 * restriction a k (w-(g+g))
      (pderiv (a-j) (pderiv (a-j) (core l h))) = D2 a j H g k x y b t*p (a-k)^(m-3) := by
  obtain ⟨_,B,_,hB,_,h₂⟩ := q.costs ht
  have he : restriction a k (w-(g+g)) (pderiv (a-j) (pderiv (a-j) (core l h))) = B :=
    (q.restricted b q.fee2).symm.trans hB.coeff
  have hm := q.three
  have hn : (((m-1:ℕ):R)-1) = ((m-2:ℕ):R) := by
    rw [show m-1=m-2+1 by omega,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have hp : p (a-k)^(m-1) = p (a-k)^(m-3)*p (a-k)^2 := by
    rw [← pow_add,show m-3+2=m-1 by omega]
  rw [q.base_root,hp,hn] at h₂
  rw [he,D2]
  apply mul_left_cancel₀ (pow_ne_zero 2 (zp (a-k)).ne_zero)
  linear_combination h₂

end StanleyM3.Cross
