module
public import StanleyM3.Gamma.Junction

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {μ : ℕ} {t : Fin m} {f : RTree → R} {D E : Op}

theorem perturb_loss (hd : Loss d D) (he : Loss e E) (hle : e ≤ d)
    (h : Agree ((n*d+e)+i) F 0) : Agree i (((D+E)^(n+1)) F - (D^(n+1)) F) 0 := by
  have ht : Loss d (D+E) := by
    intro j f hf
    rw [LinearMap.add_apply];exact (hd hf).vanish_add (he (hf.mono (by omega)))
  induction n generalizing i with
  | zero =>
    rw [zero_mul,zero_add] at h
    rw [pow_one,pow_one,LinearMap.add_apply,add_sub_cancel_left]
    exact he h
  | succ n ih =>
    rw [pow_succ',pow_succ' D,mul_apply_eq_comp,mul_apply_eq_comp,
      LinearMap.add_apply,add_sub_right_comm,← map_sub]
    rw [Nat.succ_mul] at h
    refine Agree.vanish_add (hd (ih (by exact h.mono (by omega)))) (he (ht.iterate ?_))
    rw [Nat.succ_mul]
    exact h.mono (by omega)

theorem value_two (g : Data a m s k l h u) (hn : n<a)
    (hf : Supports a L e (l+h) f) :
    response l h f n = T n (m-1) l h f + T n m l h f := by
  rw [response,← pencil_one,← pencil_one,← eval_sub,eval_eq_sum_range' (Nat.lt_succ_of_le
    (pencil_deg g.toPair f)),layer_sum]
  simp only [one_pow,mul_one]
  apply sum_last_two (by have := g.three;omega)
  intro i hi
  have hv := Nat.mul_le_mul_right a hi
  rw [Nat.succ_mul] at hv
  obtain ⟨D,hD,he⟩ := hf
  have hh := hD.original_pow (agree_sub.mpr g.original |>.mono
    (show i*a+(n+1) ≤ (m-1)*a+s+1 by omega))
  rw [← bigDelta,pencil_difference g.toPair hD he] at hh
  exact layers_agree (remove_factorial hh) (by omega)

def marker (a k j e : ℕ) (z : ℚ) (v : RTree) :=
  -slope (a-k) v + scalar z * StanleyM3.Gamma.paidMark a j e v

def down (a k : ℕ) : Op := (-1:R) • Pairing.part (a-k)
def up (a j e : ℕ) (z : ℚ) : Op := scalar z • (shift e • Pairing.part (a-j))

theorem down_apply (a k : ℕ) (v : RTree) : down a k v.Q = -slope (a-k) v := by
  rw [down,LinearMap.smul_apply,smul_eq_mul,neg_one_mul];rfl

theorem marker_apply (a k j e : ℕ) (z : ℚ) (v : RTree) :
    (down a k + up a j e z) v.Q = marker a k j e z v := by
  rw [LinearMap.add_apply,down_apply];rfl

namespace Mismatch
variable (H : Mismatch g x y q w b j μ e t)
include H

theorem down_dir : Direction a j (price a j e) (down a k) :=
  (H.direction H.past).scale (Pairing.low_degree (by simp))
theorem up_dir (z : ℚ) : Direction a j (price a j e) (up a j e z) :=
  H.raised.scale (low_const _ _)
theorem marked (z : ℚ) : Supports a j e (l+h) (marker a k j e z) :=
  ⟨_,H.down_dir.add (H.up_dir z),fun _ _ => marker_apply ..⟩

theorem wiggle (z : ℚ) :
    T w (m-1) l h (marker a k j e z) = T w (m-1) l h (fun x => -slope (a-k) x) := by
  have hh := H.half
  have hl := H.large
  have hq := H.charge
  have hspace := H.space
  have hk := H.past
  have hm := g.three
  have hd : Loss (a-k) (down a k) :=
    loss_atom (i:=0) (fun _ h => by omega) (by omega)
  have he : Loss (a-j-e) (up a j e z) := by
    rw [up,smul_smul]
    exact loss_atom ((weight_pure (shift_pure e)).low.vanish_right _) (by omega)
  have hv : (m-2)*(a-k) + (a-j-e) + (w+1) ≤ (m-1)*a+s+1 := by
    have hw := H.order
    have hs := H.short_change
    have := H.start
    have ha := Nat.mul_le_mul_left (m-2) (show k ≤ a by omega)
    have h' (b : ℕ) : (m-1)*b = (m-2)*b+b := by
      rw [← Nat.succ_mul,show (m-2).succ=m-1 by omega]
    rw [h' k] at hw
    rw [Nat.mul_sub,h' a];omega
  have hp := perturb_loss hd he (by omega) ((agree_sub.mpr g.original).mono hv)
  rw [show m-2+1=m-1 by omega,agree_sub] at hp
  have ht := hp w (by omega)
  rw [← bigDelta,panel_factor g.toPair (H.down_dir.add (H.up_dir z))
    (f:=marker a k j e z) (fun _ _ => marker_apply ..),
    panel_factor g.toPair H.down_dir (f:=fun x => -slope (a-k) x) (fun _ _ => down_apply ..)] at ht
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ht

end Mismatch

end StanleyM3.Gamma
