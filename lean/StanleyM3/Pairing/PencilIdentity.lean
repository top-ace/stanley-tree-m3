module
public import StanleyM3.Pairing.LeadingWeight

/-! Evaluate at parameter one and differentiate once. At the first possible
layer these operations separate total mark degrees m and m-1. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {f g : RTree → R}

def shifted (f : RTree → R) (x : RTree) := x.Q + f x

theorem sum_last_two {f : ℕ → R} (hm : 1 ≤ m) (hl : ∀ j < m-1, f j = 0) :
    ∑ j ∈ Finset.range (m+1), f j = f (m-1) + f m := by
  rw [Finset.sum_range_succ]
  congr 1
  conv_lhs => rw [← Nat.sub_add_cancel hm,Finset.sum_range_succ]
  rw [Finset.sum_eq_zero (fun i hi => hl i (Finset.mem_range.mp hi)),zero_add]

theorem pencil_deg (p : Pair a m s l h u u) (f : RTree → R) :
    (pencil f l-pencil f h).natDegree ≤ m :=
  (natDegree_sub_le _ _).trans (max_le ((lin_degree ..).trans_eq p.lenL)
    ((lin_degree ..).trans_eq p.lenR))

theorem pencil_one (f : RTree → R) (l : Multiset RTree) :
    (pencil f l).eval 1 = product (shifted f) l := by
  simp only [pencil,lin_eval,one_mul]
  rfl

theorem pencil_shift (f : RTree → R) (l : Multiset RTree) :
    (pencil f l).comp (X+1) = linProd (shifted f) f l := by
  unfold pencil
  induction l using Multiset.induction_on with
  | empty => simp [linProd]
  | cons z l ih =>
    rw [lin_cons,mul_comp,add_comp,C_comp,mul_comp,X_comp,C_comp,ih,lin_cons,shifted,map_add]
    ring

namespace Stage
variable (w : Stage a m s k L e l h u)
include w

theorem at_one (hf : Supports a L e (l+h) f) :
    layer (product (shifted f) l - product (shifted f) h) (m*k) =
      T (m*k) (m-1) l h f + T (m*k) m l h f := by
  rw [← pencil_one,← pencil_one,← eval_sub,eval_eq_sum_range' (Nat.lt_succ_of_le
    (pencil_deg w.toPair f)),layer_sum]
  simp only [one_pow,mul_one]
  exact sum_last_two (by have := w.three; omega) (fun _ hj => w.lower_zero hf hj)

theorem at_one_derivative (hf : Supports a L e (l+h) f) :
    layer ((linProd (shifted f) f l - linProd (shifted f) f h).coeff 1) (m*k) =
      T (m*k) (m-1) l h f * (↑(m-1) : R) + T (m*k) m l h f * (m:R) := by
  rw [← pencil_shift,← pencil_shift,← sub_comp,
    Connected.comp_coeff_sum (pencil_deg w.toPair f),layer_sum]
  simp only [coeff_X_add_one_pow,show ∀ i:ℕ, i.choose 1 = i from by simp,layer,map_mul,
    map_natCast,coeff_mul_natCast]
  apply sum_last_two (m := m) (f := fun i => T (m*k) i l h f * (i:R)) (by have := w.three; omega)
  intro j hj
  rw [w.lower_zero hf hj,zero_mul]

theorem top_from_derivative (hf : Supports a L e (l+h) f)
    (hz : layer (product (shifted f) l-product (shifted f) h) (m*k) = 0) :
    T (m*k) m l h f =
      layer ((linProd (shifted f) f l - linProd (shifted f) f h).coeff 1) (m*k) := by
  rw [w.at_one hf] at hz
  rw [w.at_one_derivative hf,eq_neg_of_add_eq_zero_left hz,
    Nat.cast_sub (show 1 ≤ m by have := w.three; omega),Nat.cast_one]
  ring

theorem eval_top (hg : Supports a L e (l+h) g) (hb : layer A 0 = layer B 0) :
    T (m*k) m l h (fun z => g z + A) = T (m*k) m l h (fun z => g z + B) := by
  have h1 : Supports a L e (l+h) (fun _ => 1) := w.constant (low_degree (by simp))
  have ht := leading_eval (P := linProd g (fun _ => 1) l - linProd g (fun _ => 1) h)
    (n := m*k) (fun i => by rw [coeff_sub,agree_sub]; exact w.mixed_agree hg h1 _) hb
  rw [T,T,panel_top w.toPair,panel_top w.toPair]
  simpa only [eval_sub,lin_eval,mul_one] using ht

end Stage
end StanleyM3.Pairing

