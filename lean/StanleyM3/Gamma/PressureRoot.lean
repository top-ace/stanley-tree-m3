module
public import StanleyM3.Gamma.Pressure

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (Present)
variable {μ : ℕ} {t : Fin m} {f : RTree → R}

theorem cross_at (p : Matching g x y) {z : RTree} (hz : z ∈ l+h) (i : Fin m) :
    Agree (k+1) (z.Q-slope (a-k) z) ((x i).Q-slope (a-k) (x i)) := by
  rw [← agree_sub,sub_sub_sub_comm,slope_difference g.toPair g.failure g.common (p.inL i) hz,
    agree_sub]
  intro d hd
  rw [Path.layer_sub,Path.layer_sub,Path.truncate_Q _ _ (by rw [g.maximal z hz];have := g.short;omega),
    Path.truncate_Q _ _ (by rw [g.left _ (p.memL i)];have := g.short;omega)]
  rcases (Nat.le_of_lt_succ hd).eq_or_lt with rfl|h'
  · rw [layer_pure_eq (show Pure d (label d z) from layer_pure ..),
      layer_pure_eq (show Pure d (label d (x i)) from layer_pure ..)]
    rfl
  rw [show layer z.P d = layer (x i).P d from g.failure.prefix _ h' z hz _ (p.inL i),sub_self,label,label,
    Path.upper_low _ h',Path.upper_low _ h',sub_self]

theorem product_evaluate (g : Data a m s k l h u) (hd : ∀ i, price a j e i ≤ i)
    (hc : CostLow (price a j e) w (bigDelta l h)) (hf : Supports a j e (l+h) f)
    (hu : Supports a j e (l+h) (fun _ => 1))
    {z : RTree} (hz : z ∈ l) (h₁ : layer (shifted f z) 0 = 0) :
    response l h f w = -layer (product (fun t => shifted f t-shifted f z) h) w := by
  have h₀ : layer (0:R) 0=layer (-shifted f z) 0 := by
    simp only [layer,map_neg,coeff_neg] at *
    rw [h₁,neg_zero,map_zero wt,coeff_zero]
  have he := Pairing.leading_eval (n:=w) (P:=linProd (shifted f) (fun _ => 1) l-
      linProd (shifted f) (fun _ => 1) h)
    (fun i => by rw [coeff_sub,agree_sub]; exact extra_agree g hd hc hf hu i) h₀
  have ht : product (fun t => shifted f t-shifted f z) l = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨z,hz,sub_self _⟩)
  simp only [eval_sub,Pairing.lin_eval,mul_one,add_zero,← sub_eq_add_neg,ht,zero_sub,layer,map_neg,
    coeff_neg] at he
  exact he

namespace Mismatch
variable (H : Mismatch g x y q w b j μ e t)
include H

theorem marked_pair (v : ℚ) :
    Agree q (shifted (marker a k j e v) (y t)) (shifted (marker a k j e v) (x t)) := by
  have hv := (weight_pure (shift_pure e)).low.vanish_mul H.delta.1
  rw [add_comm,H.charge,mul_sub,agree_sub] at hv
  apply (agree_sub.mp (H.diagQ t).1).add
  have he := H.matched_mark g.upper g.short le_rfl H.above t
  rw [marker,marker,he]
  exact (Agree.refl _ _).add ((Agree.refl _ _).mul hv)

theorem marked_prefix (v : ℚ) {d : RTree} (_hd : d ∈ l+h) :
    Agree (k+1) (shifted (marker a k j e v) d) (d.Q-slope (a-k) d) := by
  rw [shifted,marker,← add_assoc,← sub_eq_add_neg]
  have hv := (((weight_pure (shift_pure e)).low.mono H.large).vanish_left (slope (a-j) d)).vanish_right
    (scalar v)
  have hh := (Agree.refl _ (d.Q-slope (a-k) d)).add hv
  rw [add_zero] at hh;exact hh

theorem response_zero (v : ℚ) : response l h (marker a k j e v) w = 0 := by
  have hz : layer (shifted (marker a k j e v) (x t)) 0=0 := by
    have hp := (g.onepair.2.1.actual (H.inL t))
    rw [H.marked_prefix v (H.inL t) 0 (by omega),Path.layer_sub,(bounds _).2,
      slope_at_zero (g.left _ (H.memL t)) g.short,bit,ite_eq_left hp]
    simp [scalar]
  rw [product_evaluate g H.affordable H.precision (H.marked v)
    (H.constant (Pairing.low_degree (by simp))) (H.memL t) hz,product,list_prod H.right,
    ← mul_prod_erase _ _ (mem_univ t)]
  have hl (i : Fin m) (_ : i ∈ univ.erase t) :=
    agree_sub.mpr (((H.marked_prefix v (H.inR i)).trans
      (cross_at H.toMatching (H.inR i) t)).trans (H.marked_prefix v (H.inL t)).symm)
  have hh := (agree_sub.mpr (H.marked_pair v)).vanish_mul (prod_low hl)
  rw [card_erase_of_mem (mem_univ t),Finset.card_univ,Fintype.card_fin,Nat.mul_add,Nat.mul_one] at hh
  rw [layers_agree hh (by have := H.order;have := g.three;omega),neg_zero]

end Mismatch

end StanleyM3.Gamma
