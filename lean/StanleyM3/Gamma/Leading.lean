module
public import StanleyM3.Gamma.Balance

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

def strand (k : ℕ) (z : ℚ) (t : RTree) := rem k t + scalar z*label k t
def chord (k : ℕ) (z : ℚ) (l h : Multiset RTree) :=
  linProd (strand k z) (fun _ => 1) l - linProd (strand k z) (fun _ => 1) h

theorem strand_eq (k : ℕ) (z : ℚ) : strand k z = shifted (baseSlope k (z-1)) := by
  funext t
  have he : initial t.P (k+1) = initial t.P k + label k t := sum_range_succ _ _
  rw [shifted,baseSlope,strand,rem,he,scalar,scalar,map_sub,map_one]
  ring

theorem eval_unique {P Q : R[X]} (h : ∀ z : ℚ, z ≠ 1 → P.eval (scalar z) = Q.eval (scalar z)) :
    P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have H := (Set.infinite_range_of_injective (show Function.Injective scalar from
    MvPolynomial.C_injective _ _)).sdiff (Set.finite_singleton (scalar 1))
  apply Set.Infinite.mono _ H
  rintro _ ⟨⟨z,rfl⟩,hz⟩
  exact h z (fun e => hz (by rw [e];exact Set.mem_singleton _))

def amplitude (_g : Data a m s k l h u) (w : ℕ) :=
  response l h (baseSlope k 0) w

namespace Frame
variable (p : Frame g x y q w)
include p

theorem amplitude_ne : amplitude g w ≠ 0 := by
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  rw [amplitude,p.standard_lead 0 i]
  simp only [scalar,map_zero,add_zero,one_pow,one_mul]
  exact neg_ne_zero.mpr (mul_ne_zero (p.diagQ i).2 (discr_ne p.toMatching i))

theorem standard_rule (z : ℚ) :
    response l h (baseSlope k z) w = amplitude g w * (1+scalar z)^(m-1) := by
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  rw [amplitude,p.standard_lead z i,p.standard_lead 0 i,scalar,scalar,map_zero]
  ring

theorem sample (z t : ℚ) (ht : t ≠ 1) :
    layer ((chord k z l h).eval (scalar t)) w =
      amplitude g w * (scalar z-scalar t)^(m-1) := by
  let v := (z-1)/(1-t)
  let A := scalar t * (1-initial g.base.P k)
  have he : (1-t)*v = z-1 := mul_div_cancel₀ _ (sub_ne_zero.mpr ht.symm)
  have he' : scalar (1-t)*scalar v = scalar (z-1) := by rw [← map_mul,he]
  have hv : layer A 0 = 0 := by
    rw [show A = _ from rfl,layer_mul_zero_index,Path.layer_sub,initial_const g.base g.positive]
    simp [layer]
  have hh (x) (hx : x ∈ l+h) :
      baseSlope k (z-1) x + scalar t = scalar (1-t)*baseSlope k v x + A := by
    rw [baseSlope,baseSlope,← he',initial_common g.toGamma hx (show g.base ∈ l+h by simp [g.mem])]
    unfold A
    rw [show scalar (1-t)=1-scalar t by simp [scalar]]
    ring
  have hh' := response_perturb g g.basic p.base_cost
    ((g.base_support v).scale (low_const _ (1-t))) hv hh
  rw [response_scale p.toMatching p.small (p.standard v) g.basic (g.base_support v),p.standard_rule]
    at hh'
  have hv' : scalar (1-t)*(1+scalar v)=scalar z-scalar t := by
    rw [mul_add,he',mul_one];simp only [scalar,map_sub,map_one];ring
  rw [chord,eval_sub,lin_eval,lin_eval,strand_eq]
  simp only [mul_one,shifted,add_assoc]
  change response l h (fun x => baseSlope k (z-1) x+scalar t) w = _
  rw [hh',← hv',mul_pow];ring

theorem lead (z : ℚ) :
    Pairing.focus w (chord k z l h) = C (amplitude g w) * (C (scalar z)-X)^(m-1) := by
  apply eval_unique
  intro t ht
  rw [focus_eval _ _ (pure_scalar t),p.sample z t ht,eval_mul,eval_C,eval_pow,eval_sub,eval_C,eval_X]

theorem chord_low (z : ℚ) (i : ℕ) : Agree w ((chord k z l h).coeff i) 0 := by
  rw [chord,coeff_sub,agree_sub,strand_eq]
  exact extra_agree g g.basic.price_le p.base_cost (g.base_support _) (g.basic.constant
    (Pairing.low_degree (by simp))) i

end Frame

end StanleyM3.Gamma
