module
public import StanleyM3.FiveDetails.Recover
public import StanleyM3.Cross.Carry

/-! Moment estimates for the derivative in the two free marks. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}
open Cross (Tilt Control rawPower deltaQ sumQ)
variable (p : Point g x y q w j)
include p

theorem Point.paired (i : Fin m) : slope (a-k) (y i)=slope (a-k) (x i) :=
  p.slope_pair i

theorem Point.control (hM : Tilt a k w n r l h M) (i t : ℕ) :
    Control (freePrice a k) M w n r (rawPower x (a-k) i t) (rawPower y (a-k) i t) := by
  have he : Control (freePrice a k) M w n r (forest l) (forest h) :=
    ⟨p.core_cost,by rw [← map_sub];exact hM.cost,
      Cross.low_forest hM.toAction (fun _ hz => hM.low _ (Multiset.mem_add.mpr (.inl hz))),
      Cross.low_forest hM.toAction (fun _ hz => hM.low _ (Multiset.mem_add.mpr (.inr hz)))⟩
  refine Control.raw (Control.newton ?_ hM.toAction hM.height) hM.toAction p.high_z
    p.price_z p.left_order p.right_order i t
  intro d
  by_cases hd : d≤m
  · have hh := he.pd hM.toAction (Cross.price_a a k) (m-d)
    rw [Cross.pd_elem g.left p.left g.pos hd,Cross.pd_elem g.right p.right g.pos hd] at hh
    exact hh.drop (Nat.factorial_pos _)
  rw [Moments.elem_vanish _ (by simp;omega),Moments.elem_vanish _ (by simp;omega)]
  exact Control.const (map_zero _) _ _ _ _

theorem Point.variations (hM : Tilt a k w n r l h M) :
    Dual n (slopeAt a k x) (change M x y) := by
  intro t
  have hv := ((p.control hM 1 t).dir).original p.price_le
  rw [rawPower,rawPower,map_sum,map_sum,← sum_sub_distrib] at hv
  convert hv using 1
  apply sum_congr rfl
  intro i _
  rw [pow_one,pow_one,hM.leibniz,hM.leibniz,hM.kill_pow (hM.fixed _ (p.inL i)),
    hM.kill_pow (hM.fixed _ (p.inR i)),p.paired,change,move,move,slopeAt]
  ring

theorem Point.mixed (hM : Tilt a k w n r l h M) : Dual n (slopeAt a k x)
    (fun i => deltaQ x y i * joint M x y i + change M x y i * sumQ x y i) := by
  intro t
  have hv := ((p.control hM 2 t).dir).original p.price_le
  rw [rawPower,rawPower,map_sum,map_sum,← sum_sub_distrib] at hv
  convert hv using 1
  apply sum_congr rfl
  intro i _
  rw [hM.leibniz,hM.leibniz,hM.kill_pow (hM.fixed _ (p.inL i)),
    hM.kill_pow (hM.fixed _ (p.inR i)),p.paired,hM.square,hM.square]
  simp only [joint,change,move,deltaQ,sumQ,slopeAt]
  ring

theorem Point.base_dual : Dual w (slopeAt a k x) (deltaQ x y) := by
  intro t
  have hv := ((p.control (Cross.no_tilt ..) 1 t).value).original p.price_le
  rw [rawPower,rawPower,← sum_sub_distrib] at hv
  convert hv using 1
  apply sum_congr rfl
  intro i _
  rw [pow_one,pow_one,p.paired,deltaQ,slopeAt,sub_mul]

theorem Point.base_mixed : Dual w (slopeAt a k x) (fun i => deltaQ x y i*sumQ x y i) := by
  intro t
  have hv := ((p.control (Cross.no_tilt ..) 2 t).value).original p.price_le
  rw [rawPower,rawPower,← sum_sub_distrib] at hv
  convert hv using 1
  apply sum_congr rfl
  intro i _
  rw [p.paired]
  simp only [deltaQ,sumQ,slopeAt]
  ring

theorem Point.diagonal (i : Fin m) : Starts q (deltaQ x y i) := by
  simpa only [neg_sub,deltaQ] using (p.diagQ i).neg

theorem Point.normalized (i : Fin m) : Starts w (deltaQ x y i*nodal (slopeAt a k x) i) := by
  have hn := Cross.finset_starts (univ.erase i) (f:=fun t => slopeAt a k x i-slopeAt a k x t)
    (d:=fun _ => k) (fun t ht => p.slope_start (mem_erase.mp ht).1.symm)
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hn
  rw [← p.order]
  exact (p.diagonal i).mul hn

theorem Point.mean_dual (hM : Tilt a k w n r l h M) :
    Dual n (slopeAt a k x) (fun i => deltaQ x y i*joint M x y i) := by
  have he := p.base_dual.carry (M:=sumQ x y) p.base_mixed p.normalized (p.variations hM)
  simpa only [add_sub_cancel_right] using (p.mixed hM).sub he

end StanleyM3.FiveDetails
