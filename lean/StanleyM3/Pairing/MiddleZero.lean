module
public import StanleyM3.Pairing.SmallExpansion

/-! A factor with zero constant term upgrades strict agreement by
one weight. At length four this eliminates the middle coefficient. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e t : ℕ} {f g : RTree → R} {ε : ℚ}

theorem product_step (hf : Agree n F G) (ha : Agree n A B)
    (h₀ : Agree 1 A 0) (h₁ : Agree 1 G 0) :
    layer (F*A) n = layer (G*B) n := by
  have hh := ((agree_sub.mpr hf).vanish_mul h₀).vanish_add
    ((agree_sub.mpr ha).vanish_mul h₁)
  rw [show (F-G)*A + (A-B)*G = F*A-G*B by ring,agree_sub] at hh
  exact hh n (Nat.lt_succ_self _)

theorem sum_low (hz : ∀ z ∈ l, Agree n (f z) 0) : Agree n (l.map f).sum 0 := by
  induction l using Multiset.induction_on with
  | empty => simp [Agree.refl]
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    exact (hz _ (Multiset.mem_cons_self _ _)).vanish_add
      (ih fun z hm => hz z (Multiset.mem_cons_of_mem hm))

theorem two_layer (F : R) (n : ℕ) : layer (2*F) n = 2*layer F n := by
  rw [two_mul,Connected.layer_add,two_mul]

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem zero_sum (ht : ∀ z ∈ v, z ∈ l+h) : Agree 1 (v.map f).sum 0 :=
  sum_low fun _ hz => (p.lead _ (ht _ hz)).low.mono p.positive

theorem linear_agree : Agree (m*k) (l.map f).sum (h.map f).sum := by
  simpa only [sel_one] using p.sel_agree p.support 1

theorem square_agree :
    layer ((l.map f).sum^2) (m*k) = layer ((h.map f).sum^2) (m*k) := by
  rw [sq,sq]
  exact product_step p.linear_agree p.linear_agree
    (p.zero_sum (fun _ hx => Multiset.mem_add.mpr (.inl hx)))
    (p.zero_sum (fun _ hx => Multiset.mem_add.mpr (.inr hx)))

theorem sel_two_agree (hz : layer (bracket l h (fun z => f z^2)) (m*k) = 0) :
    layer (sel f l 2) (m*k) = layer (sel f h 2) (m*k) := by
  rw [bracket,StanleyM3.Path.layer_sub,sub_eq_zero] at hz
  apply mul_left_cancel₀ (two_ne_zero : (2:R) ≠ 0)
  rw [← two_layer,← two_layer,sel_two,sel_two,StanleyM3.Path.layer_sub,
    StanleyM3.Path.layer_sub,p.square_agree,hz]

theorem middle_agree (hz : layer (bracket l h (fun z => label k z*f z^2)) (m*k) = 0) :
    layer (middleTerm (label k) f l) (m*k) = layer (middleTerm (label k) f h) (m*k) := by
  have ht : (l.map (label k)).sum = (h.map (label k)).sum := by
    rw [← sel_one,← sel_one,p.toGamma.sel (by have := p.three;omega)]
  have hs : Agree 1 (h.map (label k)).sum 0 :=
    sum_low (fun _ _ => (weight_pure (layer_pure _ _)).low.mono p.positive)
  have hc : Agree (m*k) (l.map fun z => label k z*f z).sum
      (h.map fun z => label k z*f z).sum := by
    simpa only [pow_one] using p.moments (p.toStage.theta (.inl p.later)) p.support 1 1
  have hu : Agree 1 (l.map fun z => label k z*f z).sum 0 :=
    sum_low (fun _ _ => ((weight_pure (layer_pure _ _)).low.mono p.positive).vanish_left _)
  have he := product_step p.linear_agree hc hu
    (p.zero_sum (fun _ hx => Multiset.mem_add.mpr (.inr hx)))
  have hd := ((agree_sub.mpr (p.sel_agree p.support 2)).vanish_mul hs)
  rw [sub_mul,agree_sub] at hd
  rw [bracket,StanleyM3.Path.layer_sub,sub_eq_zero] at hz
  rw [middleTerm,middleTerm,Connected.layer_add,Connected.layer_add,
    StanleyM3.Path.layer_sub,StanleyM3.Path.layer_sub,hz,he,ht,mul_comm _ (sel _ _ _),
    mul_comm _ (sel _ _ _),hd _ (Nat.lt_succ_self _)]

end Probe
end StanleyM3.Pairing

