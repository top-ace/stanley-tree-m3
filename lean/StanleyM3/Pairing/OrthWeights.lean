module
public import StanleyM3.Pairing.Present
public import StanleyM3.M3.Repeated

/-! The ordinary x-row and the x²-row on three branches. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g : RTree → R}

theorem lin_constant (g : RTree → R) (hj : j ≤ l.card) (A : R) :
    (linProd g (fun _ => A) l).coeff j = A^j * sel g l (l.card-j) := by
  simpa only [mul_one,lin_sel g l hj] using lin_scale g (fun _ => 1) l A j

theorem panel_constant (p : Pair a 3 s l h u u) (A : R) :
    panel l h (fun _ => A) 2 = A^2 * bracket l h Q := by
  rw [panel,coeff_sub,pencil,pencil,lin_constant _ (by rw [p.lenL]; decide),
    lin_constant _ (by rw [p.lenR];decide),p.lenL,p.lenR,← mul_sub]
  simp only [show 3-2=1 by decide,sel_one,bracket]

theorem product_const (l : Multiset RTree) (A : R) :
    product (fun _ => A) l = A^l.card := by
  rw [product,Multiset.map_const',Multiset.prod_replicate]

theorem initial_shift (g : Gamma a m s k l h u) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    WeightAt (y.Q-initial x.P k) k (label k y) := by
  rw [initial_common g hx hy]
  exact shifted_prefix (by rw [g.maximal y hy]; have := g.short;omega)

namespace Gamma
variable (w : Gamma a 3 s k l h u)
include w

theorem orth_first : WeightAt (bracket l h Q) (3*k) (labelDelta k l h) := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  let A := -initial x.P k
  have hu : Supports a k 0 (l+h) (fun _ => 1) := w.basic.constant (low_degree (by simp))
  have hz := w.basic.low hu 2
  rw [panel_constant w.toPair,one_pow,one_mul] at hz
  refine ⟨hz,?_⟩
  have h₀ : layer (A^2) 0 = 1 := by
    rw [show A^2=(initial x.P k)^2 from neg_sq _,layer_pow_zero_index,initial_const _ w.positive,
      one_pow]
  have hp (v : Multiset RTree) (hs : ∀ z ∈ v, z ∈ l+h) (hv : v.card = 3) :
      layer (product (shifted (fun _ => A)) v) (3*k) = product (label k) v := by
    rw [← hv]
    apply (weight_product _).value
    intro z hz
    simpa only [shifted,A,sub_eq_add_neg] using initial_shift w hx' (hs z hz)
  have he := w.basic.at_one (w.basic.constant
    ((initial_low x.P (show k ≤ k+1 by omega)).neg) : Supports a k 0 (l+h) (fun _ => A))
  rw [StanleyM3.Path.layer_sub,hp l (fun _ hm => Multiset.mem_add.mpr (.inl hm)) w.lenL,
    hp h (fun _ hm => Multiset.mem_add.mpr (.inr hm)) w.lenR,T,T,
    panel_top w.toPair,product_const,product_const,w.lenL,w.lenR,sub_self,
    (WeightAt.zero (3*k)).value,add_zero,show 3-1=2 by decide,panel_constant w.toPair,
    layer_right hz,h₀,one_mul] at he
  exact he.symm

theorem orth_second : layer (M3.sel Q l 2) (3*k) = layer (M3.sel Q h 2) (3*k) := by
  have hu : Supports a k 0 (l+h) (fun _ => 1) := w.basic.constant (low_degree (by simp))
  have hv := w.basic.lower_zero hu (j := 1) (by decide)
  rw [T,panel,coeff_sub,pencil,pencil,lin_first_const _ (by rw [w.lenL]; decide),
    lin_first_const _ (by rw [w.lenR]; decide),w.lenL,w.lenR,one_mul,one_mul,
    StanleyM3.Path.layer_sub,sub_eq_zero] at hv
  exact hv

omit w in
theorem sum_Q_zero (t : Multiset RTree) (ht : t.card = 3) :
    layer (t.map Q).sum 0 = 3 := by
  rw [sum_layer]
  simp only [fun x => (bounds x).2,Multiset.map_const',Multiset.sum_replicate,ht,
    nsmul_eq_mul,Nat.cast_ofNat,mul_one]

theorem orth_square : layer (bracket l h (fun z => z.Q^2)) (3*k) = 6*labelDelta k l h := by
  have he : (l.map Q).sum^2 - (h.map Q).sum^2 =
      bracket l h Q * ((l.map Q).sum + (h.map Q).sum) := by unfold bracket; ring
  have hv := congrArg (fun x => layer x (3*k)) he
  rw [StanleyM3.Path.layer_sub,layer_left w.orth_first.low,w.orth_first.value,
    Connected.layer_add,sum_Q_zero l w.lenL,sum_Q_zero h w.lenR] at hv
  have hs (v : Multiset RTree) :
      (v.map fun z => z.Q^2).sum = (v.map Q).sum^2 - 2*M3.sel Q v 2 := by
    rw [sel_two,sub_sub_cancel]
  rw [bracket,hs,hs,StanleyM3.Path.layer_sub,StanleyM3.Path.layer_sub,
    StanleyM3.Path.layer_sub,two_layer,two_layer,w.orth_second,sub_sub_sub_cancel_right,hv]
  ring

end Gamma
end StanleyM3.Pairing

