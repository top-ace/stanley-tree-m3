module
public import StanleyM3.Pairing.ThetaWeight

/-! Isolate the two endpoint products in the quadratic comparison. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {f g : RTree → R}

theorem bracket_const (p : Pair a m s l h u v) (A : R) :
    bracket l h (fun _ => A) = 0 := by
  simp [bracket,p.lenL,p.lenR]

theorem shifted_square (w : Gamma a 3 s k l h u) (ha : layer A 0 = 1) :
    layer (bracket l h (fun z => (z.Q-A)*(z.Q-A))) (3*k) = 4*labelDelta k l h := by
  rw [bracket_congr (g := fun z => z.Q^2 - (2*A)*z.Q + A^2) (fun _ _ => by ring),
    bracket_add,bracket_const w.toPair,add_zero,bracket_sub,bracket_scale,
    StanleyM3.Path.layer_sub,w.orth_square,layer_right w.orth_first.low,w.orth_first.value,
    two_layer,ha]
  ring

namespace Deck
variable (D : Deck m l h)

theorem level_Q (p : Pair a m s l h u v) (hi : i < a) :
    D.level Q i = D.col (label i) :=
  D.col_congr fun z hz => truncate_Q z _ (by rw [p.maximal z hz]; exact hi)

theorem contrast_zero (he : Agree n (bracket l h f) 0) (hi : i < n) :
    contrast Fr m (D.level f i) = 0 := by
  rw [D.contrast_level,layers_agree he hi,map_zero]

theorem label_zero (he : Agree n (bracket l h (fun z => label k z*f z)) 0)
    (hi : k+i < n) : form Fr m (D.col (label k)) (D.level f i) = 0 := by
  rw [form_apply,← D.level_pure (f := label k) (fun _ _ => layer_pure _ _)]
  exact D.contrast_zero he hi

theorem after_shift (x : RTree) (hi : k ≤ i) :
    D.level (fun z => z.Q - initial x.P k) i = D.level Q i := by
  apply D.col_congr
  intro z _
  rw [StanleyM3.Path.layer_sub,initial_layer,ite_eq_right (not_lt.mpr hi),sub_zero]

end Deck

namespace Unmatched
variable (w : Unmatched a 3 s k l h u) (D : Deck 3 l h)
include w

theorem label_sum_zero (hi : i < 3*k) : contrast Fr 3 (D.col (label i)) = 0 := by
  rw [← D.level_Q w.toPair (hi.trans w.narrow)]
  exact D.contrast_zero w.orth_first.low hi

theorem label_sum_top : contrast Fr 3 (D.col (label (3*k))) = emb (labelDelta k l h) := by
  rw [← D.level_Q w.toPair w.narrow,D.contrast_level,w.orth_first.value]

theorem label_form_zero (hi : i < 2*k) :
    form Fr 3 (D.col (label k)) (D.col (label i)) = 0 := by
  rw [← D.level_Q w.toPair (show i < a by have := w.short;omega)]
  exact D.label_zero w.orth_theta.low (by omega)

theorem label_form_top : form Fr 3 (D.col (label k)) (D.col (label (2*k))) =
    3*emb (labelDelta k l h) := by
  rw [← D.level_Q w.toPair w.short,form_apply,
    ← D.level_pure (f := label k) (fun _ _ => layer_pure _ _),show k+2*k=3*k by omega,
    D.contrast_level,w.orth_theta.value,map_mul,map_ofNat]

theorem orthsum :
    ∑ t ∈ Ico 1 k, form Fr 3 (D.col (label (k+t))) (D.col (label (k+(k-t)))) =
      -2*emb (labelDelta k l h) := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  let f := fun z : RTree => z.Q - initial x.P k
  have hf (z) (hz : z ∈ l+h) : Agree k (f z) 0 :=
    (initial_shift w.toGamma hx' hz).low
  have he := congrArg (contrast Fr 3) (D.endpoints hf hf w.positive)
  rw [show k+k+k=3*k by omega,D.contrast_level,
    shifted_square w.toGamma (initial_const _ w.positive),map_mul,map_ofNat,map_add,
    map_add,map_sum,mul_comm (D.level f (k+k)),show k+k=2*k by omega] at he
  have h₀ (i) (hi : k ≤ i) (hu : i < a) : D.level f i = D.col (label i) :=
    (D.after_shift x hi).trans (D.level_Q w.toPair hu)
  rw [h₀ k le_rfl (by have := w.short;omega),h₀ _ (by omega) w.short,
    ← form_apply,w.label_form_top D] at he
  have hs :
      ∑ t ∈ Ico 1 k, contrast Fr 3 (D.level f (k+t)*D.level f (k+(k-t))) =
      ∑ t ∈ Ico 1 k, form Fr 3 (D.col (label (k+t))) (D.col (label (k+(k-t)))) := by
    apply sum_congr rfl
    intro t ht
    have := (mem_Ico.mp ht).2
    have := w.short
    rw [h₀ _ (by omega) (by omega),h₀ _ (by omega) (by omega)]
    rfl
  rw [hs] at he
  linear_combination -he

end Unmatched
end StanleyM3.Pairing

