module
public import StanleyM3.Pairing.Endpoint

/-! At N L = mk compare the endpoint scalars 1 and 2. The first-layer
equations would give 2^N = 2, contradicting N ≥ 2. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}


namespace Extension
variable (w : Extension a m s k L l h u)
include w

theorem shifted_at (z : ℚ) :
    T (m*k) m l h (dropTo L z) = -(scalar z ^ (m-1) * endpoint L m l h) := by
  have hm : 1 ≤ m := (by have := w.three; omega)
  have hp := w.positive.trans_le w.lower
  have h₀ (t : Multiset RTree) (ht : t.card = m) (hs : ∀ y ∈ t, y ∈ l+h) :
      layer (product (shifted (dropTo L z)) t) (m*k) = 0 ∧
      layer ((linProd (shifted (dropTo L z)) (dropTo L z) t).coeff 1) (m*k) =
        -(scalar z ^ (m-1)*sel (label L) t (m-1)) := by
    have hh (y : RTree) (hy : y ∈ t) := drop_shifted
      (x := y) (L := L) (by rw [w.maximal _ (hs y hy)]; have := w.half; omega) z
    have hq := weight_product (f := shifted (dropTo L z))
      (f' := fun y => scalar z * label L y) hh
    rw [ht] at hq
    refine ⟨layers_agree hq.low (Nat.mul_lt_mul_of_pos_left w.past hm),?_⟩
    rw [← w.equality]
    exact lin_slope (dropTo L z) (shifted (dropTo L z)) ht hh (fun _ _ => drop_const hp _ _) hm
  obtain ⟨hl₀,hl₁⟩ := h₀ l w.lenL (fun _ hz => Multiset.mem_add.mpr (.inl hz))
  obtain ⟨hh₀,hh₁⟩ := h₀ h w.lenR (fun _ hz => Multiset.mem_add.mpr (.inr hz))
  rw [w.phase.top_from_derivative (w.support z) (by rw [StanleyM3.Path.layer_sub,hl₀,hh₀,sub_zero]),
    coeff_sub,StanleyM3.Path.layer_sub,hl₁,hh₁,endpoint,mul_sub]
  ring

theorem endpoint_identity (z : ℚ) :
    (-1:R)^m * labelDelta k l h =
      ((scalar z-1)^(m-1) - scalar z^(m-1))*endpoint L m l h := by
  have he (t : Multiset RTree) :
      layer (sel (adjusted k L z) t (m-1)) (m*k) =
        (scalar z-1)^(m-1) * sel (label L) t (m-1) := by
    rw [← w.equality,sel_peak (f := adjusted k L z) (fun x _ => adjusted_degree w.lower _ _)]
    simp only [adjusted_top w.lower,sel_scale]
  have hh := w.unshifted (z := z) (.inr w.past)
  rw [w.shifted_at,StanleyM3.Path.layer_sub,he,he,← mul_sub,← endpoint] at hh
  linear_combination -hh

theorem impossible : False := by
  have hm := w.three
  have h1 := w.endpoint_identity 1
  have h2 := w.endpoint_identity 2
  rw [scalar,map_one,sub_self,zero_pow (show m-1 ≠ 0 by omega),one_pow,zero_sub,neg_one_mul] at h1
  rw [scalar,map_ofNat,show (2:R)-1=1 by ring,one_pow,h1] at h2
  have hn : endpoint L m l h ≠ 0 := by
    exact neg_ne_zero.mp (h1.symm.trans_ne
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) w.nonzero))
  have hpow : (2:R)^(m-1) ≠ 2 := by
    have he := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ m-1 by omega)
    exact_mod_cast (show (2:ℕ)^(m-1) ≠ 2 by omega)
  apply hpow
  apply mul_right_cancel₀ hn
  linear_combination h2

end Extension

theorem Unmatched.limit (w : Unmatched a m s k l h u) :
    ¬ CommonUpper (l+h) (m*k/(m-1)) := by
  intro hu
  let L := m*k/(m-1)
  have hm := w.three
  have hn : 0 < m-1 := by omega
  have hL : (m-1)*L ≤ m*k := Nat.mul_div_le _ _
  have he : k ≤ L := by
    rw [show L = _ from rfl,Nat.le_div_iff_mul_le hn,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hb : 2*L < a :=
    (Nat.mul_le_mul_right L (show 2 ≤ m-1 by omega)).trans_lt (hL.trans_lt w.narrow)
  have ht : m*k < (m-1)*(L+1) := by
    rw [Nat.mul_comm (m-1),← Nat.div_lt_iff_lt_mul hn]
    exact Nat.lt_succ_self _
  exact Extension.impossible ⟨w,he,hb,hu,hL,ht⟩

theorem firstlayer (g : Gamma a m s k l h u) :
    (∀ j < m, Match l h (fun z => label k z ^ j)) ∧
    (l.map (label k) ≠ h.map (label k) →
      (∀ x ∈ l, ∀ y ∈ h, label k x ≠ label k y) ∧ gap l h u u = m*k ∧
      ¬ CommonUpper (l+h) (m*k/(m-1))) := by
  refine ⟨fun _ hj => g.powers hj,fun he => ?_⟩
  let w : Unmatched a m s k l h u := ⟨g,he⟩
  exact ⟨fun _ hx _ hy => w.disjoint hx hy,w.gap_eq,w.limit⟩

end StanleyM3.Pairing

