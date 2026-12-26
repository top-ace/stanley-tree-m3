module
public import StanleyM3.Gamma.Order
public import StanleyM3.M3.BookSignal

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open MvPolynomial (pderiv)
open StanleyM3.Path (CommonUpper)
variable {D : ℕ → ℕ}

theorem from_row (g : Data a m s k l h u) (hd : D a = 0) {z : RTree} (hz : z ∈ l)
    (hrow : CostLow D n ((h.map fun y => tailQ y-tailQ z).prod)) :
    CostLow D n (bigDelta l h) := by
  have hh : layer ((cost D (-tailQ z)).coeff 0) 0 ≠ 0 := by
    rw [map_neg,coeff_neg,layer,map_neg,coeff_neg,neg_ne_zero]
    exact (cost_constant D (F:=tailQ z) (by
      rw [tail_prefix (x:=z) rfl _ z.order_pos,P_zero])).trans_ne one_ne_zero
  have he : ∀ i, X^n ∣ (transformed a l h u u (cost D)).coeff i := by
    apply g.eval_dvd (cost_graded D) hh
    rw [transformed,cost_at_mark,delta,map_sub,map_mul,true_root hz (g.left _ hz),
      zero_mul,zero_sub,map_mul,other_product g.right,map_neg (cost D),map_mul (cost D)]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hrow _)
  have hv := dvd_eval he (cost D (p a))
  rw [transformed,cost_full] at hv
  exact (g.cost_parts hd hv).2

namespace Frame
variable (f : Frame g x y q w)
include f

theorem improve (ha : D a = 0) (i : Fin m)
    (h₀ : CostLow D q (tailQ (y i)-tailQ (x i)))
    (h₁ : ∀ j : Fin m, CostLow D k (tailQ (y j)-tailQ (x i))) :
    CostLow D w (bigDelta l h) := by
  apply from_row g ha (f.memL i)
  rw [list_prod f.right,← mul_prod_erase _ _ (mem_univ i),← f.order]
  apply h₀.mul
  unfold CostLow
  rw [map_prod]
  have hc : (m-1)*k = ∑ _j ∈ univ.erase i, k := by
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,smul_eq_mul]
  rw [hc,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => h₁ j

theorem pair_agree (i : Fin m) : Agree q (y i).P (x i).P :=
  agree_sub.mp (f.diagP i).1

theorem matched_mark (hu : CommonUpper (l+h) L) (hb : 2*L<a) (hi : i ≤ L) (hq : i < q)
    (t : Fin m) : slope (a-i) (y t) = slope (a-i) (x t) := by
  have h₁ := g.maximal _ (f.inR t)
  have h₂ := g.maximal _ (f.inL t)
  by_cases hz : i=0
  · rw [hz,Nat.sub_zero,slope,slope,top_deriv h₁,top_deriv h₂]
  have he := hu.same (f.inR t) (f.inL t) (h₁.trans h₂.symm)
  rw [slope,slope,← Path.E_eq h₁,← Path.E_eq h₂]
  exact ((he.mono (show i-1 ≤ L by omega)).full_mark (by omega) (by omega)
    ((f.pair_agree t).mono hq.le)).mpr ⟨hu _ hi (by omega) _ (f.inR t) _ (f.inL t),
      f.pair_agree t _ hq⟩

theorem tail_cost (ht : 2*L < a) (i : Fin m)
    (hp : ∀ d ≤ L, Agree (q-price a L e (a-d)) (slope (a-d) (y i)) (slope (a-d) (x i))) :
    CostLow (price a L e) q (tailQ (y i)-tailQ (x i)) := by
  have h₁ := g.maximal _ (f.inR i)
  have h₂ := g.maximal _ (f.inL i)
  have hv := rho_start h₂ h₁ (g.separate (f.memL i) (f.memR i))
  rw [f.diag] at hv
  apply CostLow.of_high (a:=a) hv.1 _ (price_low ht e)
  · intro j hj
    have he := price_changed hj
    refine ⟨by omega,?_⟩
    by_cases ha : j=a
    · rw [ha,map_sub,tail_no_top h₁,tail_no_top h₂,sub_zero]
      exact Agree.refl _ _
    have hh := hp (a-j) (by omega)
    rw [Nat.sub_sub_self he.2] at hh
    rwa [map_sub,slope_tail h₁ (by omega),slope_tail h₂ (by omega),agree_sub]
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((Connected.tail_degree _).trans_eq h₁) ((Connected.tail_degree _).trans_eq h₂))

theorem base_cost : CostLow (price a k 0) w (bigDelta l h) := by
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  have ht := g.stage le_rfl g.short g.upper
  refine f.improve ht.price_a i (f.tail_cost g.short i ?_) (fun j => ht.cross (f.memL i) (f.memR j))
  intro d hd
  rw [f.matched_mark g.upper g.short hd (hd.trans_lt f.above)]
  exact Agree.refl _ _

end Frame

end StanleyM3.Gamma
