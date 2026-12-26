module
public import StanleyM3.Cross.SiteRatio

/-! The cost and coefficient of the new free layer. -/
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

def coefficient (a m j w g : ℕ) (x y : Fin m → RTree) (b : Fin m) :=
  layer (principalProduct a j x y b) (fee m w g)

include q

theorem Site.coef_ne (b : Fin m) : coefficient a m j w g x y b ≠ 0 := (q.base_start b).2

theorem Site.coef_pd (b : Fin m) : pderiv (a-j) (coefficient a m j w g x y b)=0 := by
  rw [coefficient,Connected.pderiv_layer,q.base_pd]
  simp [layer]

omit q in
theorem Site.coef_pure (b : Fin m) : Pure (fee m w g) (coefficient a m j w g x y b) :=
  layer_pure ..

theorem Site.cross_book (hh : Book a m s j l h u v (rate a j) n 1 0) (b : Fin m) :
    At (-cross (line a j) h (x b)) n
      (subst a (-origin a j 1) (headTerm a j n l h)) := by
  have hb : (-line a j (x b)).coeff 0 = -origin a j 1 := by
    rw [coeff_neg]
    exact congrArg Neg.neg (hh.large _ (q.left_mem b))
  have hd := hh.signal.evaluate hb
  rw [part_evaluation hh.free.x (show cost (rate a j) (-origin a j 1) = C (-origin a j 1) by
    rw [map_neg,hh.free.fixed_origin,map_neg]),core,map_sub,Polynomial.map_sub,
    HighCol.factor_image _ q.left,HighCol.factor_image _ q.right,eval_sub,line,
    HighCol.factors_eval,HighCol.factors_eval,HighCol.cross_zero _ (q.paired.mem_left b),
    zero_sub] at hd
  exact hd

theorem Site.account : Book a m s j l h u v (rate a j) (fee m w g) 1 0 := by
  obtain ⟨n,hh⟩ := q.available
  let b : Fin m := ⟨0,by have := q.three;omega⟩
  have he := ((q.cross_book hh b).order hh.nonzero).symm.trans
    ((q.leg_product b).order (mul_ne_zero (pow_ne_zero _ (zp _).ne_zero) (q.coef_ne b)))
  rwa [← he]

theorem Site.root (b : Fin m) :
    subst a (-(1+p (a-j))) (headTerm a j (fee m w g) l h) =
      coefficient a m j w g x y b * p (a-j)^(m-1) := by
  have hh := ((q.cross_book q.account b).coeff.symm.trans (q.leg_product b).coeff)
  rw [show origin a j 1=1+p (a-j) by simp [origin],mul_comm] at hh
  exact hh

theorem Site.band :
    Band ((m-1)*a) a (headTerm a j (fee m w g) l h) := by
  refine ⟨(part_interval _ _ q.core_low).mono (by omega),?_⟩
  rw [← Nat.succ_mul,show (m-1).succ=m by have := q.three;omega]
  exact head_high q.toPair ..

end StanleyM3.Cross
