module
public import StanleyM3.Gamma.OddStep

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)

def tune (k q : ℕ) (v : ℚ) (z : RTree) := rem k z + scalar v*label q z
def tone (k q : ℕ) (v : ℚ) (z : RTree) := dropTo k 0 z + scalar v*label q z

theorem tune_eq (k q : ℕ) (v : ℚ) : tune k q v = shifted (tone k q v) := by
  funext z
  rw [tune,← drop_eq,shifted,shifted,tone,add_assoc]

theorem tune_low (v : ℚ) {z : RTree} (hh : k < z.order) (hq : k < q) :
    Agree (k+1) (tune k q v z) 0 := by
  apply (rem_low hh).vanish_add
  exact ((weight_pure (show Pure q (label q z) from layer_pure ..)).low.mono hq).vanish_right _

def volume (q i : ℕ) (v : ℚ) : Fr := if i=q then 1+emb (scalar v) else 1

theorem modulated (v : ℚ) {z : RTree} (ho : q < z.order) (hk : k < q) (i : ℕ) :
    entry i (tune k q v z) = volume q i v * entry i (rem k z) := by
  rw [tune,entry_add,volume,entry,entry,layer_zero_mul (pure_scalar v),map_mul]
  by_cases he : i=q
  · subst i
    rw [ite_eq_left rfl,layer_pure_eq (show Pure q (label q z) from layer_pure ..),
      rem,Path.layer_sub,initial_layer,ite_eq_right (by omega),sub_zero,Path.truncate_Q _ _ ho,
      label,add_mul,one_mul]
  rw [ite_eq_right he,one_mul,layer_pure_zero (show Pure q (label q z) from layer_pure ..) he,
    map_zero,mul_zero,add_zero]

theorem Parity.power {t : Fin m → Fr} {U V : Fin m → R} (p : Parity t q k 0 U V)
    (hk : k<q) (ht : 2*q ≤ 3*k → Span t 2 (fun i => (alpha t i)^2)) (r : ℕ) :
    Parity t q k r (fun i => U i^(r+1)) (fun i => V i^(r+1)) := by
  induction r with
  | zero => simpa using p
  | succ r ih =>
    simp only [pow_succ' _ (r+1)]
    exact p.step ih hk ht

namespace Frame
variable (p : Frame g x y q w)
include p

theorem tuned (v : ℚ) :
    Parity (pts k x) q k 0 (tune k q v ∘ y) (tune k q v ∘ x) := by
  have hk := p.above
  have h₁ (t) : q < (x t).order := by rw [g.left _ (p.memL _)]; exact p.high.2
  have h₂ (t) : q < (y t).order := by rw [g.right _ (p.memR _)]; exact p.high.2
  have h₃ (i) : entries (minus (tune k q v ∘ y) (tune k q v ∘ x)) i =
      fun j => volume q i v * deltaRow k x y i j := by
    funext j
    simp only [entries,minus,Function.comp_def,entry_sub,modulated v (h₁ j) hk,
      modulated v (h₂ j) hk,deltaRow,remRow,mul_sub]
  have h₄ (i) : entries (plus (tune k q v ∘ y) (tune k q v ∘ x)) i =
      fun j => volume q i v * sumRow k x y i j := by
    funext j
    simp only [entries,plus,Function.comp_def,entry_add,modulated v (h₁ j) hk,
      modulated v (h₂ j) hk,sumRow,remRow,mul_add]
  constructor
  · simpa only [zero_add,one_mul,Function.comp_apply] using fun i => tune_low v (hk.trans (h₂ i)) hk
  · simpa only [zero_add,one_mul,Function.comp_apply] using fun i => tune_low v (hk.trans (h₁ i)) hk
  · intro j
    rw [zero_mul,add_zero]
    apply agree_zero.mpr
    intro i hi
    apply emb_injective
    rw [map_zero]
    change entries _ i j = _
    simp only [h₃,p.delta_low hi,mul_zero]
  · intro i hi
    rw [h₄]
    exact (p.mean hi).scale _
  intro i hi h
  rw [h₃]
  exact (Twisted.prop (p.proportional (n:=i) (by simp at h;exact h))).scale _

theorem tuned_moment (v : ℚ) :
    layer (bracket l h (fun z => tune k q v z ^ (m-1))) w = 0 := by
  have hm := g.three
  have hv := (p.tuned v).power p.above p.quadratic (m-2)
  rw [show m-2+1=m-1 by omega] at hv
  have hh := hv.odd w (by rw [show m-2+1=m-1 by omega,p.order]) (.inr (by omega))
  have ht := hh.cancel p.distinct (r:=0) (by omega)
  simp only [entries,minus,Function.comp_apply,entry,Path.layer_sub,map_sub,pow_zero,one_mul,
    sum_sub_distrib,sub_eq_zero] at ht
  rw [bracket,Path.layer_sub,strip,strip,list_sum p.left,list_sum p.right,sub_eq_zero]
  apply emb_injective
  rw [map_sum,map_sum];exact ht.symm

end Frame

end StanleyM3.Gamma
