module
public import StanleyM3.Pairing.UpperSpace

/-! After translation the top mark degree is the product of the
linear forms -1+zθ+wJ. Extracting the w-coefficients leaves the
unmarked variable z as an arbitrary rational scalar. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e t : ℕ} {f g : RTree → R} {ε : ℚ}

def offset (k : ℕ) (z : ℚ) (x : RTree) := -1 + scalar z * label k x

def mixedCoeff (l h : Multiset RTree) (f g : RTree → R) (q : ℕ) :=
  (linProd f g l - linProd f g h).coeff q

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem clean_top (z w : ℚ) :
    T (m*k) m l h (raw a k L e 0 ε z w) =
    T (m*k) m l h (fun y => offset k z y + scalar w*f y) := by
  rw [p.raw_eq p.zero_prior]
  let H := fun y => scalar w*f y + scalar z*label k y
  have hh : Supports a L e (l+h) H :=
    (p.support.scale (low_const _ w)).plus ((p.toStage.theta (.inl p.later)).scale
      (low_const _ z))
  obtain ⟨x,hx⟩ := p.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hb : layer (-initial x.P k) 0 = layer (-1:R) 0 := by
    have hh := initial_const x p.positive
    simp only [layer] at hh ⊢
    rw [map_neg,coeff_neg,hh,map_neg,map_one,coeff_neg,coeff_one,ite_eq_left rfl]
  calc
    _ = T (m*k) m l h (fun y => H y + -initial x.P k) := by
      apply T_congr
      intro y hy
      rw [tested,baseSlope,initial_common p.toGamma hy hx']
      unfold H
      ring
    _ = T (m*k) m l h (fun y => H y + -1) := p.eval_top hh hb
    _ = _ := by apply T_congr; intro y _; unfold H offset; ring

theorem clean_profile (z : ℚ) (hq : q ≤ m) :
    (profile a m k L e 0 l h ε m q).eval (scalar z) =
      (m.factorial:R) * layer (mixedCoeff l h (offset k z) f q) (m*k) := by
  let P := linProd (offset k z) f l - linProd (offset k z) f h
  have he : profilePoly a m k L e 0 l h ε z m = C (m.factorial:R) * focus (m*k) P := by
    apply scalar_ext
    intro w
    rw [p.profilePoly_eval p.zero_prior,p.clean_top,T,panel_top p.toPair,eval_mul,
      eval_C,focus_eval _ _ (pure_scalar _)]
    unfold P
    rw [eval_sub,lin_eval,lin_eval]
  have hh := congrArg (fun Q : R[X] => Q.coeff q) he
  rw [profilePoly,tape_coeff _ hq,coeff_C_mul,focus_coeff] at hh
  exact hh

theorem leading_mixed (hq : q ≤ m) :
    layer (mixedCoeff l h (label k) f q) (m*k) = deltaAt k l h g q := by
  have he (t : Multiset RTree) (ht : t.card = m) (hs : ∀ z ∈ t, z ∈ l+h) :
      layer ((linProd (label k) f t).coeff q) (m*k) = (linProd (label k) g t).coeff q := by
    have hh := (lin_leading (l := t) (g := label k) (g' := label k) (f := f) (f' := g)
      (i := k) (j := k) (fun z _ => weight_pure (layer_pure z.P k))
      (fun z hz => p.lead z (hs z hz)) q).value
    rwa [ht,← Nat.add_mul,Nat.sub_add_cancel hq] at hh
  rw [mixedCoeff,deltaAt,coeff_sub,coeff_sub,StanleyM3.Path.layer_sub,
    he l p.lenL (fun _ hz => Multiset.mem_add.mpr (.inl hz)),
    he h p.lenR (fun _ hz => Multiset.mem_add.mpr (.inr hz))]

end Probe

theorem Here.two_profile (w : Here a m s k j b t l h u) (z : ℚ) :
    layer (mixedCoeff l h (offset k z) (scaled (k-t) (newMark j t)) 2) (m*k) =
    (1+scalar z)^(m-2)*deltaAt k l h (scaled (k-t) (upperLayer j t)) 2 := by
  have hm := w.three
  have hp := w.probe.profile_identity w.zero_prior (q := 2) (by omega)
  rw [w.second_lower_zero w.few,mul_zero,add_zero] at hp
  have he := congrArg (eval (scalar z)) hp
  rw [w.probe.clean_profile z (by omega),eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X,
    mul_left_comm] at he
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) :
      (m.factorial:R) ≠ 0)
  exact he

end StanleyM3.Pairing

