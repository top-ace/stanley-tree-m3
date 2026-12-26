module
public import StanleyM3.Pairing.Transfer

/-! The endpoint of the affine range uses the actual intervening
segments. Recover their full omitted polynomials before rebuilding
the common route. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ} {D : Deck m l h}

def upperSpace (D : Deck m l h) (k j t : ℕ) :=
  affinePlane (D.col (label k)) (D.col (scaled (k-t) (upperLayer j t)))

namespace Here
variable (w : Here a m s k j b t l h u) (D : Deck m l h)
include w

theorem paid_early (hi : i < 2*k) :
    D.level (scaled (k-t) (newMark j t)) i ∈ upperSpace D k j t := by
  by_cases hk : i < k
  · rw [D.level_low (n := k) (fun _ hx => (w.j_lead hx).low) hk]
    exact Submodule.zero_mem _
  rw [show i = k+(i-k) by omega]
  exact w.probe.affine_layer D w.toUnmatched w.few (w.nonlinear D) (by omega)

theorem unscaled_early (hi : i < k+t) :
    D.level (newMark j t) i ∈ upperSpace D k j t := by
  have hs := w.small.2
  have he := w.paid_early D (i := k-t+i) (by omega)
  change D.level (fun z => shift (k-t) * newMark j t z) (k-t+i) ∈ _ at he
  rw [D.level_pure (f := fun _ => shift (k-t)) (fun _ _ => shift_pure _),
    D.col_const,smul_mul_assoc,one_mul] at he
  have h := (upperSpace D k j t).smul_mem (emb (shift (k-t)))⁻¹ he
  rwa [inv_smul_smul₀ (emb_ne (shift_ne _))] at h

theorem upper_member (hi : i < j-b) : D.col (upperLayer j i) ∈ upperSpace D k j t := by
  by_cases ht : i < t
  · obtain ⟨c,hc⟩ := D.col_common (w.initialSame _ ht)
    rw [hc]
    unfold upperSpace
    exact Submodule.smul_mem _ _ (base_plane _ _)
  have hw := w.width
  have hq := Nat.mul_le_mul_right (j-k) (show 2 ≤ m-1 by have := w.three;omega)
  have hs := w.after
  have hv : D.level (newMark j t) i = D.col (upperLayer j i) := by
    apply D.col_congr
    intro z hz
    rw [newMark,Connected.layer_add,StanleyM3.Path.layer_sub,initial_layer,
      ite_eq_right ht,sub_zero,label,upper_low z (show i < j by omega),add_zero,
      truncate_Q _ _ (by rw [(w.present hz).upper_order w.jpos]; omega)]
    rfl
  rw [← hv]
  exact w.unscaled_early D (by have := w.tpos; omega)

theorem paid_endpoint :
    D.level (scaled (k-t) (newMark j t)) (2*k) ∈ upperSpace D k j t := by
  have ht := w.small
  have hu := w.transfer D (W := upperSpace D k j t) (fun _ hi => w.upper_member D hi)
  have he : D.level (newMark j t) (k+t) =
      D.level (fun z => (upper z j).Q) (k+t) := by
    apply D.col_congr
    intro z _
    rw [newMark,Connected.layer_add,StanleyM3.Path.layer_sub,initial_layer,
      ite_eq_right (by omega),sub_zero,label,upper_low z (show k+t < j by omega),add_zero]
  change D.level (fun z => shift (k-t) * newMark j t z) (2*k) ∈ _
  rw [show 2*k = k-t+(k+t) by omega,
    D.level_pure (f := fun _ => shift (k-t)) (fun _ _ => shift_pure _),
    D.col_const,smul_mul_assoc,one_mul,he]
  exact Submodule.smul_mem _ _ (hu _)

theorem paid_full (hi : i ≤ 2*k) :
    D.level (scaled (k-t) (newMark j t)) i ∈ upperSpace D k j t := by
  rcases hi.eq_or_lt with e|e
  · rw [e]; exact w.paid_endpoint D
  exact w.paid_early D e

theorem second_mixed :
    layer (bracket l h (fun z =>
      label k z^(m-3) * (scaled (k-t) (newMark j t) z)^2)) (m*k) = 0 := by
  obtain ⟨D⟩ := has_deck w.toPair
  let F := scaled (k-t) (newMark j t)
  let U := D.col (label k)
  let V := D.col (scaled (k-t) (upperLayer j t))
  have hm := w.three
  have he : m*k = (m-3)*k+3*k := by rw [← Nat.add_mul,Nat.sub_add_cancel hm]
  have hp (z : RTree) (_ : z ∈ l+h) : Pure ((m-3)*k) (label k z^(m-3)) := by
    rw [Nat.mul_comm]
    exact pure_pow (layer_pure _ _) _
  apply emb_injective
  rw [← D.contrast_level,map_zero,he,
    D.level_pure (f := fun z => label k z^(m-3)) (g := fun z => F z ^ 2) hp,
    show D.col (fun z => label k z^(m-3)) = U^(m-3) from map_pow D.col _ _,
    show (fun z => F z^2) = (fun z => F z * F z) from funext (fun _ => sq _),
    D.level_mul,Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  rintro ⟨i,q⟩ hi
  have hiq := Finset.mem_antidiagonal.mp hi
  change contrast Fr m (U^(m-3) * (D.level F i * D.level F q)) = 0
  have hz (n) (hn : n < k) : D.level F n = 0 :=
    D.level_low (n := k) (fun _ hx => (w.j_lead hx).low) hn
  by_cases h₁ : i < k
  · rw [hz i h₁,zero_mul,mul_zero,map_zero]
  by_cases h₂ : q < k
  · rw [hz q h₂,mul_zero,mul_zero,map_zero]
  have hu : U^(m-3) ∈ tests U V (m-3) := by
    simpa using test_monomial U V (show (m-3)+0 ≤ m-3 by omega)
  apply (w.probe.vanishing D).zero
  apply tests_mono (show (m-3)+(1+1) ≤ m-1 by omega)
  exact test_product hu (test_product (plane_tests U V (w.paid_full D (by
    change i+q = 3*k at hiq;omega))) (plane_tests U V (w.paid_full D (by
    change i+q = 3*k at hiq;omega))))

end Here
end StanleyM3.Pairing

