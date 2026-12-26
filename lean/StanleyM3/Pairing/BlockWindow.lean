module
public import StanleyM3.Pairing.ProfileIdentity

/-! Weight support of one ordered collection of marks. The last position
carries the extra bookkeeping weight e. The other two have indices
a-i and a-k. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ}

theorem Gamma.big_window (w : Gamma a m s k l h u)
    (hn : layer (bigDelta l h) i ≠ 0) :
    (m-1)*a+s < i ∧ i ≤ m*a := by
  refine ⟨lt_of_not_ge (fun he => hn (layers_agree (agree_sub.mpr w.original)
    (Nat.lt_succ_of_le he))),?_⟩
  apply (le_natDegree_of_ne_zero hn).trans
  rw [bigDelta,map_sub]
  apply (natDegree_sub_le ..).trans
  apply max_le
  · exact (forest_bound _).1.trans_eq (by rw [total_equal w.left,w.lenL])
  exact (forest_bound _).1.trans_eq (by rw [total_equal w.right,w.lenR])

theorem layer_after_pd (hn : layer (pd a j F) i ≠ 0) : layer F (j*a+i) ≠ 0 := by
  intro h
  have e := pd_layer F a j (j*a+i)
  rw [h,pd_zero_poly,ite_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at e
  exact hn e.symm

theorem weight_account (hi : i ≤ a) (hk : k ≤ a) (hl : L ≤ a)
    (hd : d ≤ n-q) (hq : q ≤ n) :
    q*(a-L)+(d*(a-k)+((n-q-d)*(a-i))) + (q*L+d*k+(n-q-d)*i) = n*a := by
  have hz : q+d+(n-q-d) = n := by omega
  calc
    _ = q*((a-L)+L)+d*((a-k)+k)+(n-q-d)*((a-i)+i) := by ring
    _ = _ := by
      rw [Nat.sub_add_cancel hl,Nat.sub_add_cancel hk,Nat.sub_add_cancel hi,
        ← Nat.add_mul,← Nat.add_mul,hz]

namespace Stage
variable (w : Stage a m s k L e l h u)
include w

theorem paid_power (he : 0 < e) (q : ℕ) (F : R) :
    (paid a L e ^ q) F = shift e ^ q * pd (a-L) q F := by
  rw [paid,ite_eq_right he.ne',sub_zero]
  have h₀ : Direction a L (price a L 0) (part (a-L)) :=
    Direction.free (by have := w.half;omega) (Nat.sub_le ..)
      (by omega) (price_last ..)
  rw [h₀.scale_pow w.shift_low,part_pow]

theorem block_value (he : 0 < e) (hi : i < k) (n q d : ℕ) :
    block a m k L e i l h n q d =
    (n.choose q:R)*((n-q).choose d:R) *
      layer (shift e^q * pd (a-i) (n-q-d)
        (pd (a-k) d (pd (a-L) q (bigDelta l h)))) (m*k) := by
  have hb := w.half
  have hk := w.cover
  rw [block,polar_part,w.paid_power he,mix,pd_const_mul
    (w.shift_low.pow q (a-k) (by omega)),pd_const_mul
    (w.shift_low.pow q (a-i) (by omega)),mul_assoc]

theorem block_interval (he : 0 < e) (hi : i < k) (hq : q ≤ n) (hd : d ≤ n-q)
    (hn : block a m k L e i l h n q d ≠ 0) :
    (m-1)*a+s+(q*(L+e)+d*k+(n-q-d)*i) < n*a+m*k ∧
    n*a+m*k ≤ m*a+(q*(L+e)+d*k+(n-q-d)*i) := by
  rw [w.block_value he hi] at hn
  have ht := right_ne_zero_of_mul hn
  rw [mul_comm,split_pure (pure_pow (shift_pure _) _)] at ht
  split at ht
  · next hc =>
    have hh := w.big_window (layer_after_pd (layer_after_pd (layer_after_pd
      (left_ne_zero_of_mul ht))))
    have ha := w.half
    have hk := w.cover
    have hw := weight_account (by omega : i ≤ a) (by omega : k ≤ a) (by omega : L ≤ a) hd hq
    rw [Nat.mul_add q,Nat.mul_comm q e]
    omega
  exact (ht rfl).elim

end Stage
end StanleyM3.Pairing

