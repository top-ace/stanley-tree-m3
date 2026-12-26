module
public import StanleyM3.Gamma.Polar

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

def rem (k : ℕ) (z : RTree) := z.Q-initial z.P (k+1)

theorem drop_eq (k : ℕ) (z : RTree) : shifted (dropTo k 0) z = rem k z := by
  simp only [shifted,dropTo,scalar,map_zero,zero_mul,add_zero,rem,sub_eq_add_neg]

theorem rem_low {z : RTree} (hh : k < z.order) : Agree (k+1) (rem k z) 0 := by
  rw [rem,agree_sub]
  intro i hi
  rw [initial_layer,ite_eq_left hi]
  exact Path.truncate_Q z _ (by omega)

theorem prefix_eq {z t : RTree} (h : Agree k z.P t.P) : initial z.P k = initial t.P k := by
  unfold initial
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem rem_diff {z t : RTree} (h : Agree (k+1) z.P t.P) :
    rem k z - rem k t = z.Q - t.Q := by
  rw [rem,rem,prefix_eq h,sub_sub_sub_cancel_right]

theorem drop_support (g : Data a m s k l h u) :
    Supports a k 0 (l+h) (dropTo k 0) := by
  have ht := g.basic.initial_slope (n:=k+1) le_rfl (.inr rfl)
    (by rw [Nat.add_sub_cancel];exact g.upper)
  apply ((g.theta.scale (low_const k 0)).minus ht).congr
  intro z _
  rw [dropTo,sub_eq_neg_add]

theorem strip {f : RTree → R} (l : Multiset RTree) (i : ℕ) :
    layer (l.map f).sum i = (l.map (fun x => layer (f x) i)).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [layer]
  | cons z l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,
      Connected.layer_add,ih]

namespace Frame
variable (f : Frame g x y q w)
include f

theorem weighted (i r : ℕ) :
    Agree w (bracket l h (fun t => label k t ^ i * rem k t ^ r)) 0 := by
  apply mixed_power
  intro z
  have he := shifted_powers g g.basic f.base_cost
    ((drop_support g).plus (g.theta.scale (low_const k z))) (r+i)
  have ee (t) : shifted (fun u => dropTo k 0 u + scalar z*label k u) t =
      rem k t+scalar z*label k t := by rw [← drop_eq,shifted,shifted,add_assoc]
  simpa only [ee] using he

theorem moment (hi : n+k*i<w) (r : ℕ) :
    ∑ t, label k (x t)^i * (layer (rem k (y t)^r) n-layer (rem k (x t)^r) n) = 0 := by
  have hh := layers_agree (f.weighted i r) hi
  rw [bracket,Path.layer_sub,strip,strip,list_sum f.left,list_sum f.right] at hh
  have he (z) : layer (label k z^i * rem k z^r) (n+k*i) =
      label k z^i * layer (rem k z^r) n := by
    rw [mul_comm,Path.layer_product_pure _ (pure_pow (show Pure k (label k z) from layer_pure ..) i),
      ite_eq_left (by omega),Nat.add_sub_cancel,mul_comm]
  simp only [he] at hh
  simp only [f.same] at hh
  simp only [mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr (sub_eq_zero.mp hh).symm

theorem first_difference (t : Fin m) : Starts q (rem k (y t)-rem k (x t)) := by
  rw [rem_diff ((f.pair_agree t).mono f.above)]
  exact f.diagQ _

end Frame

end StanleyM3.Gamma
