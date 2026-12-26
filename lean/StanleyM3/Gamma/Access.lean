module
public import StanleyM3.Gamma.Modified

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (CommonUpper)
variable {f : RTree → R}

structure Access (g : Data a m s k l h u) (L e w : ℕ) : Prop where
  stage : Stage a m s k L e l h u
  cost : CostLow (price a L e) w (bigDelta l h)

theorem Frame.full_cost (p : Frame g x y q w) (hu : CommonUpper (l+h) q)
    (hh : 2*q<a) : Access g q 0 w := by
  have ht := g.stage p.above.le hh hu
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  refine ⟨ht,p.improve ht.price_a i (p.tail_cost hh i ?_) (fun j => ht.cross (p.memL i) (p.memR j))⟩
  intro d hd
  rcases hd.eq_or_lt with rfl|hd
  · have hv := (hu.same (p.inR i) (p.inL i)
      ((g.maximal _ (p.inR i)).trans (g.maximal _ (p.inL i)).symm))
    have hp : 0 < d := g.positive.trans p.above
    rw [price_last,Nat.sub_zero,slope,slope,← Path.E_eq (g.maximal _ (p.inR i)),
      ← Path.E_eq (g.maximal _ (p.inL i))]
    exact ((hv.mono (show d-1 ≤ d by omega)).mark_test hp
      (by rw [g.maximal _ (p.inR i)];exact hh) (p.pair_agree i)).mpr
      (hu _ le_rfl hp _ (p.inR i) _ (p.inL i))
  rw [p.matched_mark hu hh hd.le hd]
  exact Agree.refl _ _

namespace Access
variable (H : Access g L e w)
include H

theorem elem_low (hf : Supports a L e (l+h) f) (hi : i ≤ m) :
    Agree w (sel (shifted f) l i) (sel (shifted f) h i) := by
  have hv := extra_agree g H.stage.price_le H.cost hf (H.stage.constant
    (Pairing.low_degree (F:=1) (by simp))) (m-i)
  rwa [lin_sel _ _ (by rw [g.lenL];omega),lin_sel _ _ (by rw [g.lenR];omega),
    g.lenL,g.lenR,Nat.sub_sub_self hi] at hv

theorem drops (he : k < L ∨ e=0) : Supports a L e (l+h) (dropTo k 0) := by
  have h₁ := H.stage.initial_slope (n:=k+1) (by have := H.stage.cover;omega)
    (by omega) (by rw [Nat.add_sub_cancel];exact g.upper)
  refine (((H.stage.theta he).scale (low_const _ 0)).minus h₁).congr ?_
  intro z _
  rw [dropTo,sub_eq_neg_add]

theorem top (hw : w<a) (hf : Supports a L e (l+h) f)
    (hz : response l h f w = 0) :
    T w m l h f = layer ((linProd (shifted f) f l - linProd (shifted f) f h).coeff 1) w := by
  have hm := g.three
  rw [two_terms g hw H.stage hf] at hz
  rw [← pencil_shift,← pencil_shift,← sub_comp,
    Connected.comp_coeff_sum (pencil_deg g.toPair f),layer_sum]
  simp only [coeff_X_add_one_pow,show ∀ i : ℕ, i.choose 1 = i from by simp,layer,map_mul,
    map_natCast,coeff_mul_natCast]
  have ht : ∑ i ∈ range (m+1), T w i l h f * (i:R) =
      T w (m-1) l h f * (↑(m-1):R) + T w m l h f * (m:R) := by
    apply sum_last_two (by omega)
    intro j hj
    have hv := Nat.mul_le_mul_right a hj
    rw [Nat.succ_mul] at hv
    rw [T,H.stage.weight_low hf (by omega),zero_mul]
  apply Eq.trans _ ht.symm
  rw [eq_neg_of_add_eq_zero_left hz,Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one]
  ring

end Access

end StanleyM3.Gamma
