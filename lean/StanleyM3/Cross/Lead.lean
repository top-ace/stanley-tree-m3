module
public import StanleyM3.Cross.RowOrder

/-! The leading product at the genuine root. It belongs to the original
weight interval even when the two smaller forests are different. -/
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

def headTerm (a k w : ℕ) (l h : Multiset RTree) := part (rate a k) w (core l h)

theorem core_high (q : Pair a m s l h u v) :
    (wt (core l h)).natDegree ≤ m*a := by
  rw [core,map_sub]
  refine (natDegree_sub_le ..).trans (max_le ((forest_bound _).1.trans_eq ?_)
    ((forest_bound _).1.trans_eq ?_))
  · rw [total_equal q.left,q.lenL]
  rw [total_equal q.right,q.lenR]

theorem head_high (q : Pair a m s l h u v) (k w : ℕ) :
    (wt (headTerm a k w l h)).natDegree ≤ m*a :=
  part_upper _ _ (core_high q)

theorem minor_vanish (q : Mixed a m s c k l h u v) (hw : w < gap l h u v) :
    part (rate a k) w (minor u v) = 0 := by
  by_cases he : u=v
  · simp [he,part,minor]
  have hs := q.below he
  have h₁ : HFT.cut a (minor u v) = minor u v := by
    rw [minor,kept,kept,ite_eq_right he,ite_eq_right (Ne.symm he),
      map_sub,forest_cut (fun x hx => (q.smallL _ hx).le),
      forest_cut (fun x hx => (q.smallR _ hx).le)]
  have h₂ := q.minor_high.trans_lt hs
  rw [part,rate_price h₁,price_inactive (Connected.pderiv_of_degree
    (h₂.trans_le (Nat.sub_le _ _))) (Connected.pderiv_of_degree h₂)]
  rw [minor,kept,kept,ite_eq_right he,ite_eq_right (Ne.symm he)]
  exact layers_agree (q.gap_small he).2.1 hw

theorem head_low (q : Mixed a m s c k l h u v)
    (b : Book a m s k l h u v (rate a k) w 1 0) (hw : w < gap l h u v) :
    Agree ((m-1)*a+s+1) (headTerm a k w l h) 0 := by
  have he := b.equation
  rw [minor_vanish q hw,zero_mul,add_zero,show origin a k 0 = 1 by simp [origin],one_mul] at he
  rw [headTerm,← he]
  exact b.lower

theorem root_cross (q : Mixed a m s c k l h u v)
    (b : Book a m s k l h u v (rate a k) w 1 0) {z : RTree} (hz : z ∈ l) :
    subst a (-(1+p (a-k))) (headTerm a k w l h) =
      -(cross (line a k) h z).trailingCoeff := by
  have hb : (-line a k z).coeff 0 = -origin a k 1 := by
    rw [coeff_neg]
    exact congrArg Neg.neg (b.large z (by simp [hz]))
  have hd := b.signal.evaluate hb
  rw [part_evaluation b.free.x (show cost (rate a k) (-origin a k 1) = C (-origin a k 1) by
    rw [map_neg,b.free.fixed_origin,map_neg]),
    show origin a k 1 = 1+p (a-k) by simp [origin],
    core,map_sub,Polynomial.map_sub,HighCol.factor_image _ q.left,
    HighCol.factor_image _ q.right,eval_sub,line,HighCol.factors_eval,HighCol.factors_eval,
    HighCol.cross_zero _ hz,zero_sub] at hd
  have he := hd.coeff.symm
  rw [coeff_neg] at he
  rw [trailingCoeff,(q.rows b).1.order z hz]
  exact he

theorem multiplier_prod (p₀ : Aligned k l h x y) (a : ℕ) (i : Fin m) :
    ∏ j, multiplier a k (x i) (y j) =
      p (a-k)^(m-1) * if tag k (y i)=tag k (x i) then 1 else 1+p (a-k) := by
  rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · calc
      _ = ∏ _j ∈ univ.erase i, p (a-k) := by
        exact prod_congr rfl fun j hj => by rw [multiplier,ite_eq_right (p₀.off (mem_erase.mp hj).1)]
      _ = _ := by simp [prod_const]
  rw [multiplier,ite_eq_left (p₀.same i)]

theorem root_head (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
    (b : Book a m s k l h u v (rate a k) w 1 0) (i : Fin m) :
    subst a (-(1+p (a-k))) (headTerm a k w l h) =
      rowLead k x y i * p (a-k)^(m-1) *
        if tag k (y i)=tag k (x i) then 1 else 1+p (a-k) := by
  rw [root_cross q b (p₀.mem_left i),(row_at q p₀ i).trail
    (mul_ne_zero (prod_ne_zero_iff.mpr (fun j _ => multiplier_ne _ _ _ _))
      (neg_ne_zero.mp (lead_ne q p₀ i))),multiplier_prod p₀,rowLead]
  ring

end StanleyM3.Cross
