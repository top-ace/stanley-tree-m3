module
public import StanleyM3.Pairing.Cutoff

/-! The two estimates on the highest mark degree, from the unshifted
pencil and from its derivative at one. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {z : ℚ}

def endpoint (L m : ℕ) (l h : Multiset RTree) :=
  sel (label L) l (m-1) - sel (label L) h (m-1)

theorem lin_slope (f g : RTree → R) (hl : l.card = m)
    (hg : ∀ x ∈ l, WeightAt (g x) L (scalar z * label L x))
    (hf : ∀ x ∈ l, layer (f x) 0 = -1) (hm : 1 ≤ m) :
    layer ((linProd g f l).coeff 1) ((m-1)*L) =
      -(scalar z ^ (m-1) * sel (label L) l (m-1)) := by
  have hh := lin_leading (f := f) (g := g) (f' := fun _ => -1)
    (g' := fun x => scalar z*label L x) hg
    (j := 0) (fun x hx => ⟨fun _ hi => by omega,hf x hx⟩) 1
  rw [hl,mul_zero,add_zero] at hh
  rw [hh.value,lin_first_const _ (by omega),hl,sel_scale,neg_one_mul]

namespace Extension
variable (w : Extension a m s k L l h u)
include w

theorem unshifted (hz : z = 0 ∨ k < L) :
    T (m*k) m l h (dropTo L z) = (-1:R)^m * labelDelta k l h -
      layer (sel (adjusted k L z) l (m-1) - sel (adjusted k L z) h (m-1)) (m*k) := by
  have hh (t : Multiset RTree) (ht : t.card = m) :
      layer (product (fun y => adjusted k L z y + -1) t) (m*k) =
      (-1:R)^m * product (label k) t - layer (sel (adjusted k L z) t (m-1)) (m*k) := by
    have he := (weight_product (f := adjusted k L z) (f' := fun y => -1 * label k y)
      (l := t) (fun y _ => adjusted_low w.lower hz y)).value
    rw [ht,product_scale,ht] at he
    rw [product_omit (f := adjusted k L z) (fun y _ => adjusted_degree w.lower _ _)
      ht (by have := w.three; omega) w.cut (Nat.mul_pos (by have := w.three; omega) w.positive),he]
  rw [w.adjust_top,T,panel_top w.toPair,StanleyM3.Path.layer_sub,hh _ w.lenL,hh _ w.lenR,
    StanleyM3.Path.layer_sub,labelDelta]
  ring

theorem shifted_vanish :
    T (m*k) m l h (dropTo L 0) = 0 := by
  have hp := w.positive.trans_le w.lower
  have hq (x : RTree) (hx : x ∈ l+h) :
      WeightAt (shifted (dropTo L 0) x) (L+1) (label (L+1) x) := by
    have ht := shifted_prefix (x := x) (n := L+1) (by rw [w.maximal x hx]; have := w.half; omega)
    simpa only [shifted,dropTo,scalar,map_zero,zero_mul,add_zero,sub_eq_add_neg] using ht
  have hzero (t : Multiset RTree) (ht : t.card = m) (hs : ∀ z ∈ t, z ∈ l+h) :
      layer (product (shifted (dropTo L 0)) t) (m*k) = 0 ∧
      layer ((linProd (shifted (dropTo L 0)) (dropTo L 0) t).coeff 1) (m*k) = 0 := by
    have he (z : RTree) (hz : z ∈ t) := hq z (hs z hz)
    have h₀ := weight_product (f := shifted (dropTo L 0)) (f' := label (L+1)) he
    have h₁ := lin_leading (g := shifted (dropTo L 0)) (g' := label (L+1))
      (f := dropTo L 0) (f' := fun z => layer (dropTo L 0 z) 0) he
      (fun z _ => WeightAt.start _) 1
    rw [ht] at h₀ h₁
    rw [mul_zero,add_zero] at h₁
    exact ⟨layers_agree h₀.low (w.next.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le _ _))),
      layers_agree h₁.low w.next⟩
  obtain ⟨hl₀,hl₁⟩ := hzero l w.lenL (fun _ hz => Multiset.mem_add.mpr (.inl hz))
  obtain ⟨hh₀,hh₁⟩ := hzero h w.lenR (fun _ hz => Multiset.mem_add.mpr (.inr hz))
  rw [w.phase.top_from_derivative (w.support 0) (by rw [StanleyM3.Path.layer_sub,hl₀,hh₀,sub_zero]),
    coeff_sub,StanleyM3.Path.layer_sub,hl₁,hh₁,sub_zero]

theorem equality : (m-1)*L = m*k := by
  apply w.cut.eq_or_lt.resolve_right
  intro hlt
  have hz (t : Multiset RTree) : layer (sel (adjusted k L 0) t (m-1)) (m*k) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((sel_bound (f := adjusted k L 0) (l := t)
      (fun z _ => adjusted_degree w.lower _ _) _).trans_lt hlt)
  have hh := w.unshifted (z := 0) (.inl rfl)
  rw [w.shifted_vanish,StanleyM3.Path.layer_sub,hz,hz,sub_zero,sub_zero] at hh
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) w.nonzero hh.symm

theorem past : k < L := by
  have hp := Nat.mul_lt_mul_of_pos_right (show m-1 < m by have := w.three; omega) w.positive
  rw [← w.equality] at hp
  exact lt_of_mul_lt_mul_left hp (Nat.zero_le _)

end Extension
end StanleyM3.Pairing

