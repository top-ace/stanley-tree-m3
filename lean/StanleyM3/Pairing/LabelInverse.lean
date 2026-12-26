module
public import StanleyM3.Pairing.Boundary

/-! The triangular mark kernel allows the inverse comparison to be
carried over to each earlier homogeneous column separately. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t : ℕ}

theorem bracket_sum {ι : Type} (S : Finset ι) (f : ι → RTree → R)
    (l h : Multiset RTree) :
    bracket l h (fun z => ∑ i ∈ S, f i z) = ∑ i ∈ S, bracket l h (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bracket]
  | insert x s hx ih =>
    simp only [sum_insert hx,bracket_add,ih]

namespace Missing
variable (w : Missing a s k j b t k l h u)
include w

theorem inverse_label (hi : i < j) :
    Agree (a+k) (bracket l h (fun z => label i z * invPoly (a+k) z)) 0 := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have ha := w.half
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h₀ : i < k
    · rw [bracket_congr (f := fun z => label i z * invPoly (a+k) z) (g := fun z => label i x * invPoly (a+k) z)
        (fun z hz => congrArg (· * invPoly (a+k) z) (w.failure.prefix i h₀ z hz x hx')),
        bracket_scale]
      exact w.inverse_sum.vanish_right _
    have hr := w.log_mark (r := i) (by unfold earlierIndex;omega) (by omega)
    have he (z) (hz : z ∈ l+h) :
        slope (a-i) z * invPoly (a+k) z =
          ∑ d ∈ range (i+1), K x (i-d) * (label d z * invPoly (a+k) z) := by
      rw [slope,← E_eq (w.maximal z hz),convolution _ (by rw [w.maximal _ hz];omega),
        Finset.sum_mul]
      apply sum_congr rfl
      intro d _
      rw [(w.same hx' hz).K_eq (show i-d ≤ j-1 by omega)
        (by rw [w.maximal _ hx'];omega),mul_assoc]
      rfl
    rw [bracket_congr he,bracket_sum _ (fun d z => K x (i-d)*(label d z * invPoly (a+k) z)),
      sum_range_succ,Nat.sub_self,K_zero,bracket_scale,one_mul] at hr
    have hh : Agree (a+k) (∑ d ∈ range i, bracket l h
        (fun z => K x (i-d)*(label d z*invPoly (a+k) z))) 0 := by
      apply agree_sum_zero
      intro d hd
      rw [bracket_scale]
      exact (ih d (mem_range.mp hd) ((mem_range.mp hd).trans hi)).vanish_right _
    have hv := hr.sub hh
    rwa [add_sub_cancel_left,sub_zero] at hv

theorem label_sq (D : Deck 3 l h) (hi : i < j) :
    form Fr 3 (D.col (label i)) (D.col (label i)) = 0 := by
  have hp := w.stageJ.coordinate hi.le (.inl hi)
    (fun d hd => w.commonBefore d (by omega))
  have he := w.stageJ.powers hp 2
  have hv := D.zero_level he (i := 2*i) (by have := w.boundary;omega)
  rw [D.level_top (f := fun z => label i z ^ 2) (g := fun z => label i z ^ 2)
    (fun z _ => weight_power (weight_pure (layer_pure _ _)) _),
    show D.col (fun z => label i z ^ 2) = D.col (label i)^2 from map_pow D.col _ _,
    sq] at hv
  exact hv

theorem label_line (D : Deck 3 l h) (hi : i < j) :
    D.col (label i) ∈ affineLine (D.col (label k)) := by
  have ha := w.narrow
  have hj := w.width3
  have hk := w.later
  have hp (z) (_ : z ∈ l+h) : WeightAt (label i z) i (label i z) :=
    weight_pure (layer_pure _ _)
  rw [← D.level_top hp]
  apply orth w.toUnmatched D (fun _ hz => (hp _ hz).low)
  · intro r
    by_cases he : r = i
    · rw [he,D.level_top hp]
      exact w.label_sum_zero D (by omega)
    have hz : D.level (label i) r = 0 := by
      funext v
      rw [Deck.level,Deck.col_apply,label,layer_pure_zero (layer_pure _ _) he,map_zero]
      rfl
    rw [hz,map_zero]
  · rw [D.level_top hp]; exact w.label_form_zero D (by omega)
  · rw [D.level_top hp];exact w.label_sq D hi
  · intro r hr _
    rcases hr.eq_or_lt with e|e
    · rw [e];exact second_plane _ _
    rw [D.level_above (f := label i) (d := i) (fun _ _ => by
      rw [label,layer_pure]
      exact natDegree_C_mul_X_pow_le ..) e]
    exact Submodule.zero_mem _
  exact (w.inverse_label hi).mono (by omega)

end Missing
end StanleyM3.Pairing

