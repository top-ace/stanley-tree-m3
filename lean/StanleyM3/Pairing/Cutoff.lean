module
public import StanleyM3.Pairing.Peaks

/-! Test directions cutting off the entire common kernel through L.
The scalar z changes just the endpoint, so one can distinguish the
strict case N L < mk and equality without a multivariate series. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}


def dropTo (L : ℕ) (z : ℚ) (x : RTree) : R :=
  -initial x.P (L+1) + scalar z * label L x

def adjusted (k L : ℕ) (z : ℚ) (x : RTree) : R :=
  dropTo L z x + initial x.P k

structure Extension (a m s k L : ℕ) (l h u : Multiset RTree) : Prop
    extends Unmatched a m s k l h u where
  lower : k ≤ L
  half : 2*L < a
  upperKnown : CommonUpper (l+h) L
  cut : (m-1)*L ≤ m*k
  next : m*k < (m-1)*(L+1)

variable {z : ℚ}

theorem drop_layer (L : ℕ) (x : RTree) (z : ℚ) (i : ℕ) :
    layer (dropTo L z x) i =
      -(if i < L+1 then label i x else 0) +
        scalar z * (if i = L then label L x else 0) := by
  have h : layer (label L x) i = if i = L then label L x else 0 := by
    rw [layer,label,layer_pure,coeff_C_mul_X_pow]
  rw [dropTo,Connected.layer_add,layer_zero_mul (pure_scalar z),
    show layer (-initial x.P (L+1)) i = -layer (initial x.P (L+1)) i by simp [layer],
    initial_layer,h]
  rfl

theorem drop_const (hl : 0 < L) (z : ℚ) (x : RTree) :
    layer (dropTo L z x) 0 = -1 := by
  simp [drop_layer,label,P_zero,hl.ne]

theorem adjusted_degree (hk : k ≤ L) (z : ℚ) (x : RTree) :
    (wt (adjusted k L z x)).natDegree ≤ L := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  change layer (adjusted k L z x) i = 0
  rw [adjusted,Connected.layer_add,initial_layer,drop_layer,ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)]
  simp

theorem adjusted_top (hk : k ≤ L) (z : ℚ) (x : RTree) :
    layer (adjusted k L z x) L = (scalar z - 1)*label L x := by
  rw [adjusted,Connected.layer_add,initial_layer,drop_layer,ite_eq_left (by omega),
    ite_eq_left rfl,ite_eq_right (by omega)]
  ring

theorem adjusted_low (hk : k ≤ L) (hz : z = 0 ∨ k < L) (x : RTree) :
    WeightAt (adjusted k L z x) k (-1 * label k x) := by
  constructor
  · apply agree_zero.mpr
    intro i hi
    rw [adjusted,Connected.layer_add,initial_layer,drop_layer,ite_eq_left (by omega),
      ite_eq_right (by omega),ite_eq_left hi]
    unfold label
    ring
  rw [adjusted,Connected.layer_add,initial_layer,drop_layer,ite_eq_left (by omega),
    ite_eq_right (show ¬ k < k by omega)]
  rcases hz with hz|hz
  · simp [hz,scalar]
  rw [ite_eq_right hz.ne]
  ring

theorem drop_shifted (hx : L < x.order) (z : ℚ) :
    WeightAt (shifted (dropTo L z) x) L (scalar z * label L x) := by
  have he (i) (hi : i ≤ L) :
      layer (shifted (dropTo L z) x) i = scalar z * (if i=L then label L x else 0) := by
    rw [shifted,Connected.layer_add,drop_layer,truncate_Q x i (by omega),
      ite_eq_left (by omega),label,← add_assoc,add_neg_cancel,zero_add]
  refine ⟨agree_zero.mpr fun i hi => ?_,by rw [he _ le_rfl,ite_eq_left rfl]⟩
  rw [he _ hi.le,ite_eq_right hi.ne,mul_zero]

namespace Extension
variable (w : Extension a m s k L l h u)
include w

theorem phase : Stage a m s k L 0 l h u := w.stage w.lower w.half w.upperKnown

theorem support (z : ℚ) : Supports a L 0 (l+h) (dropTo L z) := by
  have hp := w.phase.initial_slope (n := L+1) le_rfl (.inr rfl)
    (by rw [Nat.add_sub_cancel]; exact w.upperKnown)
  have hb := (w.phase.coordinate le_rfl (.inr rfl) w.upperKnown).scale (low_const L z)
  exact (hb.minus hp).congr (fun x _ => by rw [dropTo,sub_eq_neg_add])

theorem adjust_top (z : ℚ) :
    T (m*k) m l h (dropTo L z) =
      T (m*k) m l h (fun y => adjusted k L z y + -1) := by
  have ha := (w.support z).plus w.phase.prefix_column
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hb : layer (-initial x.P k) 0 = layer (-1:R) 0 := by
    have ht := initial_const x w.positive
    simp only [layer] at ht ⊢
    rw [map_neg,coeff_neg,ht,map_neg,map_one,coeff_neg,coeff_one,ite_eq_left rfl]
  rw [← w.phase.eval_top (g := adjusted k L z) ha hb,T,T,panel_top w.toPair,panel_top w.toPair]
  have he (t : Multiset RTree) (ht : ∀ y ∈ t, y ∈ l+h) :
      product (fun y => adjusted k L z y + -initial x.P k) t = product (dropTo L z) t := by
    unfold product
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun y hy => by
      rw [adjusted,initial_common w.toGamma (ht y hy) hx',add_neg_cancel_right])
  rw [he l (fun _ hy => Multiset.mem_add.mpr (.inl hy)),
      he h (fun _ hy => Multiset.mem_add.mpr (.inr hy))]

end Extension
end StanleyM3.Pairing

