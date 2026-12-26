module
public import StanleyM3.Cross.SiteLead

/-! Completion excludes the k further weights above the bottom of the restored interval. -/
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

include q

theorem Site.small_total : s<a-j := by
  have hh := q.weak_room
  have hm := q.three
  have hv := q.less
  have hk := Nat.le_mul_of_pos_left j (show 0<m-1 by omega)
  omega

theorem Site.big : Pairing.CostLow (freePrice a j) (fee m w g) (core l h) := by
  rw [Pairing.CostLow,freePrice,← rate_price (cut_core q.toPair)]
  exact q.account.big

theorem Site.original_x (n : ℕ) :
    Agree (fee m w g+1) (mix a (a-j) 1 n (core l h)) 0 := by
  have hz := price_a a j
  have hv : freePrice a j (a-j)=0 := price_last q.pos q.j_pos _
  have he := q.partial
  rw [headTerm,part,rate_price (cut_core q.toPair)] at he
  have h₁ : part (freePrice a j) (fee m w g) (pderiv a (core l h))=0 :=
    (zero_part hz ..).symm.trans he
  have h₂ := next_cost (zero_partial hz q.big) h₁
  exact (zero_cost_pd hv h₂ n).original (price_le (Nat.zero_le _))

theorem Site.original_z :
    Starts (fee m w g) (mix a (a-j) 0 (m-1) (core l h)) := by
  have hh := q.high.detect (by have := q.three;omega) (by have := q.short;omega)
  rw [headTerm,pd_part q.account.free.z] at hh
  exact ⟨(zero_cost_pd (show freePrice a j (a-j)=0 from price_last q.pos q.j_pos _) q.big
    (m-1)).original (price_le (Nat.zero_le _)),part_detect hh⟩

theorem Site.delta_z :
    Starts (fee m w g) (mix a (a-j) 0 (m-1) (delta l h u v)) := by
  rw [full_mix q.toPair q.cancel_small q.small_total]
  simpa only [add_zero] using q.original_z.mul (forest_start u)

theorem Site.room_extra : (m-1)*j+s+k<fee m w g := by
  by_contra! hw
  have hp := q.weak_room
  have hk := q.later
  have hm := q.three
  have hj := q.short
  have h₀ : (m-1)*(a-j)+(m-1)*j=(m-1)*a := by
    rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega)]
  have h₁ : (m-1)*a+a=m*a := by
    rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  let r := a-(fee m w g-(m-1)*j-s-1)
  have hb : a-k<r := by unfold r;omega
  have ha : r≤a := Nat.sub_le _ _
  have hn : m*a+s+1=0*a+(m-1)*(a-j)+r+fee m w g := by unfold r;omega
  obtain ⟨z,hz⟩ := q.exists_left
  have he : pderiv a (pderiv r z.Q) = 0 := by
    rw [MvPolynomial.pderiv_comm,top_deriv (q.left _ hz),MvPolynomial.pderiv_one]
  have he' : pderiv (a-j) (pderiv r z.Q) = 0 :=
    Connected.pderiv_of_degree ((pd_bound ((bounds z).1.trans_eq (q.left z hz)) r).trans_lt
      (by omega))
  apply q.delta_z.2
  refine mix_vanish (zero_delta q.toPair) q.pos (by omega) (by omega) hn
    ((prepared q.toMixed).relation q.toPair hz hb ha) he he' ?_ q.delta_z.1 ?_ ?_
  · rw [full_mix q.toPair q.cancel_small q.small_total,q.no_top (by omega),zero_mul]
  · intro _
    rw [full_mix q.toPair q.cancel_small q.small_total]
    exact (q.original_x _).vanish_left _
  rw [Centroid.constant_layer,ite_eq_left rfl,Centroid.single_deriv,Centroid.coeff_Q]
  exact Nat.cast_nonneg _

theorem Site.strong_room : (m-1)*(j+g)+s+k<w := by
  rw [Nat.left_distrib,← q.fee_eq]
  have := q.room_extra
  omega

end StanleyM3.Cross
