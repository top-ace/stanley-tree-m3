module
public import StanleyM3.Pairing.Missing

/-! All weights of the residual sum vanish. The mixed and squared
sums have sufficient precision for the orthogonal-column argument. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ} {f g : RTree → R}

theorem Deck.level_above (D : Deck m l h)
    (hd : ∀ z ∈ l+h, (wt (f z)).natDegree ≤ d) (hi : d < i) : D.level f i = 0 := by
  funext r
  rw [Deck.level,Deck.col_apply,layer,coeff_eq_zero_of_natDegree_lt
    ((hd _ (D.mem r)).trans_lt hi),map_zero]
  rfl

namespace Missing
variable (w : Missing a s k j b t n l h u)
include w

theorem residual_degree (hx : x ∈ l+h) : (wt (residual j n x)).natDegree ≤ j := by
  rw [residual,map_sub]
  apply (natDegree_sub_le _ _).trans
  have hh := w.room3
  have ha := w.half
  apply max_le _ (initial_degree _ (by omega))
  rw [E_eq (w.maximal x hx)]
  exact (slope_bound (w.maximal x hx) _).trans (by omega)

theorem paid_degree (hx : x ∈ l+h) :
    (wt (paidMark k j n x)).natDegree ≤ j+(k-n) := by
  rw [paidMark,scaled,map_mul,Nat.add_comm]
  exact natDegree_mul_le.trans (Nat.add_le_add
    (by rw [shift_pure]; exact natDegree_C_mul_X_pow_le ..) (w.residual_degree hx))

theorem paid_sum : bracket l h (paidMark k j n) = 0 := by
  have he := w.stageJ.sel_agree w.probe.support 1
  rw [sel_one,sel_one] at he
  rw [bracket,sub_eq_zero]
  exact he.eq_of_bound
    ((bound_sum (fun _ hz => w.paid_degree (Multiset.mem_add.mpr (.inl hz)))).trans_lt w.cost_bound)
    ((bound_sum (fun _ hz => w.paid_degree (Multiset.mem_add.mpr (.inr hz)))).trans_lt w.cost_bound)

theorem paid_paired :
    Agree (3*k) (bracket l h (fun z => label k z * paidMark k j n z)) 0 := by
  rw [bracket,agree_sub]
  simpa only [pow_one] using w.stageJ.moments (w.stageJ.theta (.inl w.later))
    w.probe.support 1 1

theorem paid_square :
    Agree (3*k) (bracket l h (fun z => paidMark k j n z ^ 2)) 0 := by
  rw [bracket,agree_sub]
  exact w.stageJ.powers w.probe.support 2

theorem residual_inverse :
    Agree (a+k) (bracket l h (fun z => residual j n z * invPoly (a+k) z)) 0 := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  let A := initial (E x j) n
  have he := (w.log_mark (r := j) (by have := w.room3;omega) w.half).sub
    (w.inverse_sum.vanish_right A)
  rw [sub_zero,← bracket_scale,← bracket_sub] at he
  rw [bracket_congr (g := fun z => slope (a-j) z * invPoly (a+k) z - A*invPoly (a+k) z)
    (fun z hz => by rw [residual,w.prefix_E hz hx',sub_mul,E_eq (w.maximal z hz)];rfl)]
  exact he

theorem paid_inverse :
    Agree (a+k) (bracket l h (fun z => paidMark k j n z * invPoly (a+k) z)) 0 := by
  simp only [paidMark,scaled,mul_assoc,bracket_scale]
  exact w.residual_inverse.vanish_right _

theorem affine (D : Deck 3 l h) :
    D.col (paidHead k j n) ∈ affineLine (D.col (label k)) := by
  have hc i : contrast Fr 3 (D.level (paidMark k j n) i) = 0 := by
    rw [D.contrast_level,w.paid_sum,(WeightAt.zero i).value,map_zero]
  have hk := w.positive
  have hv := w.probe.vanishing D
  rw [← D.level_top w.probe.lead]
  apply w.orth_after D hc _ _ _ _ (fun _ hi =>
    D.contrast_zero w.paid_inverse (by have := w.narrow;omega))
  · exact D.label_zero w.paid_paired (by omega)
  · rw [D.level_top w.probe.lead]
    exact hv.plane le_rfl (second_plane _ _) (second_plane _ _)
  · rw [D.level_top w.probe.lead]
    intro hn i hi he
    rw [show i = k+(i-k) by omega]
    exact w.probe.affine_layer D w.toUnmatched (by decide) hn (by omega)
  intro i hi _ _
  rw [D.level_low (fun _ hz => (w.probe.lead _ hz).low) hi,map_zero,LinearMap.zero_apply]

end Missing
end StanleyM3.Pairing

