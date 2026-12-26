module
public import StanleyM3.Pairing.Binomial

/-! The pencil at a single label position. The zero-order slope is the
indicator of that position. The omitted common part can be removed
before the genuine-root comparison. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical

def bit (x : RTree) (j : ℕ) : ℚ := if Present x j then 1 else 0

theorem bit_zero (x : RTree) : bit x 0 = 1 := by simp [bit,present_zero]

theorem slope_at_zero (hx : x.order = a) (hj : 2*j < a) :
    layer (slope (a-j) x) 0 = scalar (bit x j) := by
  by_cases h : j = 0
  · rw [h,Nat.sub_zero,slope,top_deriv hx,bit_zero]
    simp [layer,scalar]
  have hp := Nat.pos_of_ne_zero h
  have he := StanleyM3.Path.indicator x hp (by omega)
  rw [hx] at he
  rw [slope_zero hx (by omega) (by omega),he]
  by_cases hs : Present x j <;> simp [bit,scalar,hs]

def baseSlope (k : ℕ) (z : ℚ) (x : RTree) := scalar z * label k x - initial x.P k

theorem base_lead (hk : k < x.order) (z : ℚ) :
    WeightAt (shifted (baseSlope k z) x) k ((1+scalar z)*label k x) := by
  have hp : Pure k (scalar z*label k x) := by
    simpa only [Nat.zero_add] using! pure_mul (pure_scalar z) (layer_pure x.P k)
  rw [shifted,baseSlope,show x.Q + (scalar z*label k x - initial x.P k) =
    x.Q - initial x.P k + scalar z*label k x by ring,add_mul,one_mul]
  exact (shifted_prefix hk).add (weight_pure hp)

namespace Gamma
variable (g : Gamma a m s k l h u)
include g

theorem basic : Stage a m s k k 0 l h u := g.stage le_rfl g.short g.upper

theorem base_support (z : ℚ) : Supports a k 0 (l+h) (baseSlope k z) :=
  (g.theta.scale (low_const k z)).minus g.basic.prefix_column

theorem base_value (z : ℚ) :
    T (m*k) (m-1) l h (baseSlope k z)+T (m*k) m l h (baseSlope k z) =
    (1+scalar z)^m * labelDelta k l h := by
  have he (t : Multiset RTree) (ht : t.card = m) (hs : ∀ y ∈ t, y ∈ l+h) :
      layer (product (shifted (baseSlope k z)) t) (m*k) =
      (1+scalar z)^m * product (label k) t := by
    have hh := weight_product (f := shifted (baseSlope k z))
      (f' := fun y => (1+scalar z)*label k y) (l := t)
      (fun y hy => base_lead (by rw [g.maximal y (hs y hy)]; have := g.short; omega) z)
    rw [ht,product_scale,ht] at hh
    exact hh.value
  rw [← g.basic.at_one (g.base_support z),StanleyM3.Path.layer_sub,
    he l g.lenL (fun _ hx => Multiset.mem_add.mpr (.inl hx)),
    he h g.lenR (fun _ hx => Multiset.mem_add.mpr (.inr hx)),labelDelta,mul_sub]

theorem base_top (z : ℚ) :
    T (m*k) m l h (baseSlope k z) = (scalar z)^m * labelDelta k l h := by
  let f := fun x => scalar z * label k x
  have hd (x : RTree) : Pure k (f x) := by
    simpa only [Nat.zero_add] using! pure_mul (pure_scalar z) (layer_pure x.P k)
  obtain ⟨x,hx⟩ := g.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hf : Supports a k 0 (l+h) f := g.theta.scale (low_const k z)
  have he (t : Multiset RTree) (ht : t.card = m) :
      layer (product (fun y => f y + -1) t) (m*k) = (scalar z)^m * product (label k) t := by
    have hp := Nat.mul_lt_mul_of_pos_right (show m-1 < m by have := g.three; omega) g.positive
    have hu (y : RTree) : (wt (f y)).natDegree ≤ k := by
      rw [hd y]; exact natDegree_C_mul_X_pow_le ..
    have hv := weight_product (f := f) (f' := f) (l := t) (fun y _ => weight_pure (hd y))
    rw [ht] at hv
    rw [product_omit (f := f) (fun y _ => hu y) ht (by have := g.three; omega) hp.le
      (by omega),hv.value,show layer (M3.sel f t (m-1)) (m*k) = 0 from
        coeff_eq_zero_of_natDegree_lt ((sel_bound (f := f) (fun y _ => hu y) _).trans_lt hp),
      sub_zero,show product f t = _ from product_scale (label k) t (scalar z),ht]
  have hb : layer (-initial x.P k) 0 = layer (-1:R) 0 := by
    have hh := initial_const x g.positive
    simp only [layer] at hh ⊢
    rw [map_neg,coeff_neg,hh,map_neg,map_one,coeff_neg,coeff_one,ite_eq_left rfl]
  rw [T_congr (f := baseSlope k z) (g := fun y => f y + -initial x.P k)
      (fun y hy => by rw [baseSlope,initial_common g hy hx',sub_eq_add_neg]),
    g.basic.eval_top hf hb,T,panel_top g.toPair,StanleyM3.Path.layer_sub,
    he l g.lenL,he h g.lenR,labelDelta,mul_sub]

theorem base_next (z : ℚ) :
    T (m*k) (m-1) l h (baseSlope k z) =
      ((1+scalar z)^m - (scalar z)^m)*labelDelta k l h := by
  rw [sub_mul,← g.base_value z,g.base_top,add_sub_cancel_right]

theorem raw_next (hx : x ∈ l+h) (z : ℚ) :
    T (m*k) (m-1) l h (fun y => scalar (-1-bit x k*z)*1 + scalar z*slope (a-k) y) =
      ((1+scalar z)^m - (scalar z)^m)*labelDelta k l h := by
  let B := slope (a-k) x-label k x
  let A := initial x.P k + scalar (-1-bit x k*z) + scalar z * B
  have hxo := g.maximal x hx
  have hk := g.short
  have hb : Low k B :=
    (low_degree ((slope_bound hxo _).trans (by omega))).sub (low_layer x.P le_rfl)
  have ha : Low k A := ((initial_low x.P (by omega : k ≤ k+1)).add
      (low_const _ _)).add ((low_const _ _).mul hb)
  have h0 : layer A 0 = 0 := by
    unfold A B
    rw [Connected.layer_add,Connected.layer_add,initial_const _ g.positive,
      layer_pure_eq (pure_scalar _),layer_zero_mul (pure_scalar _),
      StanleyM3.Path.layer_sub,slope_at_zero hxo hk,label,upper_low x g.positive]
    simp only [scalar,map_sub,map_neg,map_one,map_mul]
    ring
  rw [← g.base_next z,← g.basic.common_shift (g.base_support z) ha h0]
  apply T_congr
  intro y hy
  have he : slope (a-k) y = B + label k y := by
    unfold B
    linear_combination slope_difference g.toPair g.failure g.common hx hy
  rw [baseSlope,he,initial_common g hy hx]
  unfold A
  ring

end Gamma
end StanleyM3.Pairing

