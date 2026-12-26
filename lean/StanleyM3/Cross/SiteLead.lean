module
public import StanleyM3.Cross.MarkEuler

/-! Recovering the entire free layer from its restriction using homogeneity in the two marks. -/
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

variable {g : ℕ} {t : Fin m} {z : RTree}
variable (q : Site a m s c k w H j g l h u v x y)

theorem radial_root (hr : r≠a) (hz : pderiv r A=0)
    (hf : radial a r n F=0) (he : subst a (-(1+p r)) F=A*p r^n) :
    subst a (-(1+p r)) (pderiv a F)=0 := by
  have hx := congrArg (subst a (-(1+p r))) hf
  rw [radial,map_sub,map_add,map_mul,map_mul,map_mul,map_natCast,he,map_zero,
    subst_at,subst_ne _ hr] at hx
  have hh := congrArg (pderiv r) he
  rw [subst_rule hr,map_neg,map_add,MvPolynomial.pderiv_one,p,pderiv_X_self,zero_add,
    pderiv_mul,hz,zero_mul,zero_add] at hh
  cases n with
  | zero =>
    rw [pow_zero,MvPolynomial.pderiv_one,mul_zero] at hh
    push_cast at hx
    unfold p at hx
    linear_combination (p r)*hh - hx
  | succ n =>
    rw [MvPolynomial.pderiv_pow,pderiv_X_self,mul_one,Nat.add_sub_cancel] at hh
    rw [pow_succ] at hx
    unfold p at hx
    linear_combination (MvPolynomial.X r)*hh - hx

include q

theorem Site.homogeneous :
    radial a (a-j) (m-1) (headTerm a j (fee m w g) l h)=0 := by
  rw [headTerm,part,rate_price (cut_core q.toPair)]
  have hm := q.three
  apply radial_layer q.j_pos (by have := q.short;omega) q.less
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    intro i t hi
    exact q.no_top hi
  exact q.core_low.mono (by omega)

theorem Site.partial : pderiv a (headTerm a j (fee m w g) l h)=0 := by
  have hm := q.three
  have hj := q.short
  have hp := q.j_pos
  let b : Fin m := ⟨0,by omega⟩
  have he := radial_root (by omega : a-j≠a) (q.coef_pd b) q.homogeneous (q.root b)
  have hl := q.band.1.pd a
  rw [map_zero] at hl
  have hh : Band ((m-2)*a) a (pderiv a (headTerm a j (fee m w g) l h)) := by
    have hv : (m-2)*a+a=(m-1)*a := by rw [← Nat.succ_mul,show (m-2).succ=m-1 by omega]
    exact ⟨hl.mono (by omega),(pd_bound q.band.2 a).trans (by omega)⟩
  exact hh.recover (by omega : 0<a-j) (by omega) he

theorem Site.head (b : Fin m) :
    headTerm a j (fee m w g) l h = coefficient a m j w g x y b*p (a-j)^(m-1) := by
  rw [← q.root b,HighCol.fixed q.partial]

theorem Site.high : High a m j (fee m w g) l h := by
  let b : Fin m := ⟨0,by have := q.three;omega⟩
  exact ⟨_,0,Site.coef_pure b,by simp [Pure],q.coef_ne b,q.coef_pd b,
    by rw [q.head b,zero_mul,add_zero]⟩

theorem Site.weak_room : (m-1)*j+s<fee m w g := by
  have hj : j<a := by have := q.short;omega
  obtain ⟨A,_,hn,_,he⟩ := q.high.slice (by have := q.three;omega) hj
  have h₂ : (m-1)*(a-j)+(m-1)*j=(m-1)*a := by rw [← Nat.left_distrib,Nat.sub_add_cancel hj.le]
  by_contra! hb
  exact (he.trans_ne (mul_ne_zero hn (pow_ne_zero _ (zp _).ne_zero)))
    (layers_agree (part_interval _ _ q.core_low) (by omega))

end StanleyM3.Cross
