module
public import StanleyM3.Gamma.GainOrder
public import StanleyM3.Gamma.Twice
@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

theorem take_linear {f b : RTree → R}
    (hp : ∀ z : ℚ, Agree n (bracket l h (fun x => (b x + scalar z*f x)^(r+1))) G) :
    Agree n (bracket l h (fun x => b x^r*f x)) 0 := by
  let F := fun x => (C (f x)*X+C (b x))^(r+1)
  have he : ∀ z, Agree n ((bracket l h F).eval (scalar z)) ((C G).eval (scalar z)) := by
    intro z
    rw [bracket_eval,eval_C]
    simp only [F,eval_pow,eval_add,eval_mul,eval_C,eval_X,mul_comm _ (scalar z),add_comm _ (b _)]
    exact hp z
  have hh := agree_coeff he 1
  rw [coeff_C,ite_eq_right (by decide),bracket_coeff] at hh
  simp only [F,affine_power _ _ (show 1 ≤ r+1 by omega),Nat.add_sub_cancel,pow_one,Nat.choose_one_right] at hh
  have he' (x) : f x*b x^r*↑(r+1:ℕ) = (r+1) • (b x^r*f x) := by
    rw [nsmul_eq_mul];ring
  simp only [he',bracket,Multiset.sum_map_nsmul,← smul_sub] at hh
  apply Agree.cancel_smul (Nat.succ_ne_zero r)
  rw [smul_zero];exact hh

namespace Gate
variable (p : Gate g x y q w b j)
include p

theorem power_gain (z c : ℚ) (r : ℕ) :
    Agree (gain w j k) (bracket l h (fun x => raisedRow k j z c x^r))
      (bracket l h (fun x => strand k z x^r)) := by
  apply double_newton (B:=initial g.base.P k) (starts_zero.mpr
    ((initial_const _ g.positive).trans_ne one_ne_zero))
    (p.translated_gain z c) (p.translated_low z) (j:=j) _ (by unfold gain;omega)
  intro x _
  rw [raisedRow,← agree_sub,add_sub_cancel_left]
  exact (weight_pure (show Pure j (label j x) from layer_pure ..)).low.vanish_right _

theorem high_test (r : ℕ) :
    Agree (gain w j k) (bracket l h (fun z => label k z^r * (label j z*rem k z))) 0 := by
  have h (z : ℚ) := take_linear (f:=label j) (b:=strand k z) (r:=1+r)
    (G:=bracket l h (fun x => strand k z x ^ (1+r+1))) (l:=l) (h:=h) (n:=gain w j k)
    (fun c => p.power_gain z c _)
  have hv := polar_power (f:=label k) (b:=rem k) (h₀:=label j) (r:=1) (i:=r) h
  simp only [pow_one,mul_comm,mul_left_comm,mul_assoc] at hv ⊢
  exact hv

theorem extend : Span (pts k x) 1 (pts j x) := by
  obtain ⟨c,hc,he⟩ := p.principal
  have hv (i) : entry (q+j) (label j (y i)*rem k (y i) - label j (x i)*rem k (x i)) =
      Moments.alpha (pts k x) i * c * pts j x i := by
    rw [p.later_label i,← mul_sub,mul_comm,entry,Path.layer_product_pure _
      (show Pure j (label j (x i)) from layer_pure ..),ite_eq_left (by omega),
      Nat.add_sub_cancel,map_mul,← he,remRow,remRow,entry,entry,Path.layer_sub,map_sub]
    rfl
  apply bridge_span p.distinct _ hc hv
  intro i hi
  apply compare_rows p.toMatching (p.high_test i)
  have := Nat.mul_le_mul_left k (show i+2 ≤ m-1 by omega)
  rw [Nat.mul_add,mul_comm k (m-1)] at this
  have := p.order
  have := p.past
  have := g.positive
  unfold gain
  omega

end Gate

end StanleyM3.Gamma
