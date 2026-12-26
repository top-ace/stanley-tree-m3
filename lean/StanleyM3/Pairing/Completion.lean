module
public import StanleyM3.Pairing.MissingAffine

/-! At its top weight a mark consists of the corresponding branch
layer plus the completion of the strictly lower mark layers. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t : ℕ}

def markedAt (j : ℕ) (x : RTree) := E x j

theorem E_top (hj : j < x.order) :
    layer (E x j) j = label j x + complete j (E x j) := by
  have he := Connected.pderiv_U x (x.order-j)
  rw [ite_eq_left (Nat.sub_le ..),Nat.sub_sub_self hj.le,U,
    Connected.pderiv_complete _ (by omega) (Nat.sub_le ..),Nat.sub_sub_self hj.le] at he
  rw [E,← he,label]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Connected.pderiv_Q_below x (mem_range.mp hi) hj]

namespace Deck
variable (D : Deck m l h)

theorem level_E (p : Pair a m s l h u v) (hj : j < a) :
    D.level (markedAt j) j = D.col (label j) +
      ∑ i ∈ range j, emb (StanleyM3.p (j-i)) • D.level (markedAt j) i := by
  have he : D.level (markedAt j) j = D.col (label j) +
      D.level (fun z => complete j (markedAt j z)) j := by
    funext r
    rw [level,level,col_apply,Pi.add_apply,col_apply,col_apply,layer_pure_eq (complete_pure _ _),
      markedAt,E_top (by rw [p.maximal _ (D.mem r)];exact hj),map_add]
  rw [he,level_C,ite_eq_left rfl]

theorem level_residual (hi : n ≤ i) :
    D.level (residual j n) i = D.level (markedAt j) i := by
  apply D.col_congr
  intro z _
  rw [residual_level,ite_eq_right (not_lt.mpr hi)]
  rfl

theorem level_paid (hi : n ≤ i) :
    D.level (paidMark k j n) (k-n+i) =
      emb (shift (k-n)) • D.level (markedAt j) i := by
  change D.level (fun z => shift (k-n)*residual j n z) (k-n+i) = _
  rw [D.level_pure (f := fun _ => shift (k-n)) (fun _ _ => shift_pure _),D.col_const,
    smul_mul_assoc,one_mul,D.level_residual hi]

end Deck

namespace Missing
variable (w : Missing a s k j b t n l h u) (D : Deck 3 l h)
include w

theorem E_common (hi : i < n) :
    ∃ c : Fr, D.level (markedAt j) i = c • (1:Vec Fr 3) := by
  apply D.col_common
  intro x hx y hy
  have he := congrArg (fun F => layer F i) (w.prefix_E hx hy)
  rw [initial_layer,initial_layer,ite_eq_left hi,ite_eq_left hi] at he
  exact he

theorem E_perp (hi : i < k+n) :
    form Fr 3 (D.col (label k)) (D.level (markedAt j) i) = 0 := by
  by_cases hl : i < n
  · obtain ⟨c,hc⟩ := w.E_common D hl
    rw [hc,form_apply,mul_smul_comm,mul_one,map_smul,
      w.label_sum_zero D (by have := w.positive;omega),smul_zero]
  have hn := w.nk
  have he := D.label_zero w.paid_paired (i := k-n+i) (by omega)
  rw [D.level_paid (not_lt.mp hl),map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (emb_ne (shift_ne _))

theorem E_perp_top (hj : j = k+n) :
    form Fr 3 (D.col (label k)) (D.level (markedAt j) j) = 0 := by
  rw [D.level_E w.toPair (by have := w.half;omega),map_add,
    w.label_form_zero D (by have := w.width3; have := w.later;omega),zero_add,map_sum]
  apply sum_eq_zero
  intro i hi
  rw [map_smul,w.E_perp D ((mem_range.mp hi).trans_eq hj),smul_zero]

theorem mixed_vanish (hj : j ≤ k+n) :
    layer (bracket l h (fun z => label k z * paidMark k j n z)) (3*k) = 0 := by
  obtain ⟨D⟩ := has_deck w.toPair
  apply emb_injective
  rw [← D.contrast_level,map_zero,show 3*k=k+(k-n+(k+n)) by have := w.nk;omega,
    D.level_pure (f := label k) (fun _ _ => layer_pure _ _),← form_apply]
  rcases hj.eq_or_lt with e|e
  · rw [D.level_paid (by omega),map_smul,← e,w.E_perp_top D e,smul_zero]
  rw [D.level_above (fun _ hz => w.paid_degree hz) (by omega),map_zero]

end Missing
end StanleyM3.Pairing

