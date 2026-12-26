module
public import StanleyM3.Gamma.TangentZero

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (upper_low CommonUpper)

theorem Access.stable (H : Access g L e w) {f f' : RTree → R}
    (hf : Supports a L e (l+h) f) (he : Supports a L e (l+h) f')
    (ha : Low L A) (h₀ : layer A 0=0) (j : ℕ) :
    T w j l h (fun z => f z + A*f' z) = T w j l h f := by
  obtain ⟨D,hD,hf⟩ := hf
  obtain ⟨E,hE,he⟩ := he
  have ht : ∀ z ∈ l+h, (D + A • E) z.Q = (fun y => f y+A*f' y) z :=
    fun z hz => by rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hf z hz,he z hz]
  have hh := cost_perturb hD hE ha (low_cost_one H.stage.half ha h₀ e) H.cost j
  have h := agree_sub.mp (hh.original H.stage.price_le) w (Nat.lt_succ_self _)
  rw [panel_factor g.toPair (hD.add (hE.scale ha)) ht,panel_factor g.toPair hD hf] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) h

theorem Access.translate (H : Access g L e w) {f : RTree → R}
    (hf : Supports a L e (l+h) f) (ha : Low L A) (h₀ : layer A 0=0) (j : ℕ) :
    T w j l h (fun z => f z + A) = T w j l h f := by
  simpa only [mul_one] using H.stable hf (H.stage.constant
    (Pairing.low_degree (F:=1) (by simp))) ha h₀ j

def accent (k q : ℕ) (v : ℚ) (z : RTree) := -label k z + scalar v*label q z

theorem accent_pair (p : Matching g x y) (v : ℚ) (q : ℕ) (i : Fin m) :
    Agree q (accent k q v (x i)) (accent k q v (y i)) := by
  have h (z : RTree) : Agree q (scalar v*label q z) 0 :=
    (weight_pure (show Pure q (label q z) from layer_pure ..)).low.vanish_right _
  rw [accent,accent,p.same]
  exact (Agree.refl _ _).add ((h _).trans (h _).symm)

theorem tone_split (g : Data a m s k l h u) (q : ℕ) (v : ℚ) {t : RTree} (ht : t ∈ l+h) :
    tone k q v t = -initial g.base.P k + accent k q v t := by
  have he : initial t.P (k+1)=initial t.P k+label k t := sum_range_succ _ _
  rw [tone,dropTo,he,initial_common g.toGamma ht (show g.base ∈ l+h by simp [g.mem]),
    accent,show scalar 0=0 from map_zero _]
  ring

namespace Frame
variable (p : Frame g x y q w)
include p

theorem top_zero (v : ℚ) (H : Access g q 0 w) (hf : Supports a q 0 (l+h) (tone k q v)) :
    T w m l h (tone k q v) = 0 := by
  have hs := p.tuned_selection v H hf
  have hl (z) (_ : z ∈ l+h) : Agree k (accent k q v z) 0 :=
    ((weight_pure (show Pure k (label k z) from layer_pure ..)).low.vanish_neg).vanish_add
      (((weight_pure (show Pure q (label q z) from layer_pure ..)).low.mono p.above.le).vanish_right _)
  rw [H.top p.small hf (p.tuned_value v),← tune_eq]
  change layer (markOne l h (tune k q v) (tone k q v)) w = _
  rw [markOne_add p.toMatching (fun _ ht => tone_split g q v ht)]
  exact layers_agree (((agree_sub.mpr hs).vanish_right _).vanish_add
    (p.marked_small (p.tuned_low v) hl (p.tuned_pair v) (accent_pair p.toMatching v q)))
      (by omega)

theorem test_one (H : Access g q 0 w) (ht : Supports a q 0 (l+h) (label q)) (i : Fin m) :
    layer (markOne l h (fun z => dropTo k 0 z+label k (x i)) (label q)) w = 0 := by
  let D := fun z => dropTo k 0 z + label k (x i)
  have hh (v : ℚ) : layer ((linProd D (label q) l-linProd D (label q) h).eval (scalar v)) w = 0 := by
    have hf : Supports a q 0 (l+h) (tone k q v) :=
      (H.drops (.inl p.above)).plus (ht.scale (low_const _ v))
    have hz := (H.translate hf (low_layer (x i).P p.above.le) (upper_low _ g.positive) m).trans
      (p.top_zero v H hf)
    rw [T,panel_top g.toPair] at hz
    rw [eval_sub,lin_eval,lin_eval]
    simp only [D,tone,add_right_comm _ (label k (x i))] at hz ⊢
    exact hz
  have he : Pairing.focus w (linProd D (label q) l-linProd D (label q) h) = 0 :=
    scalar_ext (fun v => by rw [focus_eval _ _ (pure_scalar v),hh,eval_zero])
  rw [markOne,← focus_coeff,he,coeff_zero]

end Frame

end StanleyM3.Gamma
