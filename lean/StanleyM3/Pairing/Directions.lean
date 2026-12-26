module
public import StanleyM3.Pairing.Costing

/-! Directional derivatives for arbitrary linear combinations of free
marks. Multipliers use only the low variables, and include the assigned
cost of their mark. The directions therefore commute, act affinely on
each branch, and preserve the cost precision. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_mul)
variable {c : ℕ → ℕ}

abbrev Op := Module.End ℚ R
def part (i : ℕ) : Op := (pderiv i).toLinearMap

theorem part_apply (i : ℕ) (F : R) : part i F = pderiv i F := rfl

def Low (L : ℕ) (F : R) : Prop := ∀ i, L < i → pderiv i F = 0

theorem low_degree (hd : (wt F).natDegree ≤ L) : Low L F :=
  fun _ hi => Connected.pderiv_of_degree (hd.trans_lt hi)

theorem Low.mul (h : Low L A) (g : Low L B) : Low L (A*B) := by
  intro i hi
  rw [pderiv_mul,h i hi,g i hi,zero_mul,mul_zero,add_zero]

theorem Low.add (h : Low L A) (g : Low L B) : Low L (A+B) :=
  fun i hi => by rw [map_add,h i hi,g i hi,zero_add]

theorem Low.sub (h : Low L A) (g : Low L B) : Low L (A-B) :=
  fun i hi => by rw [map_sub,h i hi,g i hi,sub_zero]

theorem low_const (L : ℕ) (c : ℚ) : Low L (MvPolynomial.C c) :=
  fun _ _ => MvPolynomial.pderiv_C

theorem Low.pow (h : Low L F) (n : ℕ) : Low L (F^n) := by
  intro i hi
  rw [MvPolynomial.pderiv_pow,h i hi,mul_zero]

inductive Direction (a L : ℕ) (c : ℕ → ℕ) : Op → Prop
  | zero : Direction a L c 0
  | atom (i : ℕ) (A : R) (lo : L < i) (hi : i ≤ a) (gap : a-i ≤ L)
      (base : Low L A) (price : CostLow c (c i) A) : Direction a L c (A • part i)
  | add {D E : Op} : Direction a L c D → Direction a L c E → Direction a L c (D+E)
  | scale {D : Op} {A : R} : Direction a L c D → Low L A → Direction a L c (A • D)

variable {D E : Op}

namespace Direction

theorem free (lo : L < i) (hi : i ≤ a) (gap : a-i ≤ L) (hc : c i = 0) :
    Direction a L c (part i) := by
  simpa only [one_smul] using Direction.atom (a := a) (c := c) i 1 lo hi gap
    (low_degree (by simp)) (by simp [CostLow,hc])

theorem sub (h : Direction a L c D) (g : Direction a L c E) : Direction a L c (D-E) := by
  have hh := g.scale (low_degree (F := -1) (by simp))
  rw [show (-1:R) • E = -E by apply LinearMap.ext; intro F; simp [smul_eq_mul]] at hh
  rw [sub_eq_add_neg]
  exact h.add hh

theorem leibniz (h : Direction a L c D) (F G : R) : D (F*G) = D F*G + F*D G := by
  induction h with
  | zero => simp
  | atom => simp only [LinearMap.smul_apply,smul_eq_mul,part_apply,pderiv_mul]; ring
  | add _ _ ih ig => simp only [LinearMap.add_apply,ih,ig]; ring
  | scale _ _ ih => simp only [LinearMap.smul_apply,smul_eq_mul,ih]; ring

theorem kill (h : Direction a L c D) (hf : Low L F) : D F = 0 := by
  induction h with
  | zero => simp
  | atom i A lo => simp [part_apply,hf i lo]
  | add _ _ ih ig => simp [ih,ig]
  | scale _ _ ih => simp [ih]

theorem affine (h : Direction a L c D) (hf : (wt F).natDegree ≤ a) : Low L (D F) := by
  induction h with
  | zero => exact low_degree (by simp)
  | atom i A _ _ gap base =>
    rw [LinearMap.smul_apply,smul_eq_mul,part_apply]
    exact base.mul (low_degree ((pd_bound hf i).trans gap))
  | add _ _ ih ig => exact ih.add ig
  | scale _ h ih => exact h.mul ih

theorem cost (h : Direction a L c D) (hf : CostLow c n F) : CostLow c n (D F) := by
  induction h with
  | zero => simp [CostLow]
  | atom i A _ _ _ _ price =>
    rw [LinearMap.smul_apply,smul_eq_mul,part_apply]
    exact (price.mul (hf.pd i)).mono (by omega)
  | add _ _ ih ig => exact ih.add ig
  | scale _ _ ih => exact ih.left _

theorem original (h : Direction a L c D) (hf : Agree (a+n) F 0) : Agree n (D F) 0 := by
  induction h with
  | zero => exact Agree.refl _ _
  | atom i A _ hi =>
    rw [LinearMap.smul_apply,smul_eq_mul,part_apply]
    have e := (hf.pd i).mono (show n ≤ a+n-i by omega)
    rw [map_zero] at e
    simpa using (Agree.refl n A).mul e
  | add _ _ ih ig => exact ih.vanish_add ig
  | scale _ _ ih => simpa using (Agree.refl n _).mul ih

theorem partial_comm (h : Direction a L c D) (hi : L < i) (F : R) :
    D (part i F) = part i (D F) := by
  induction h with
  | zero => simp
  | atom j A _ _ _ base =>
    simp only [LinearMap.smul_apply,smul_eq_mul,part_apply,pderiv_mul,base i hi,
      zero_mul,zero_add,MvPolynomial.pderiv_comm j i]
  | add _ _ ih ig =>
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,ih,ig]
  | scale _ ha ih =>
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,ih]
    rw [part_apply,part_apply,pderiv_mul,ha i hi,zero_mul,zero_add]

theorem commute (h : Direction a L c D) (g : Direction a L c E) : Commute D E := by
  suffices ∀ F, D (E F) = E (D F) by
    show D*E = E*D
    exact LinearMap.ext this
  intro F
  induction g with
  | zero => simp
  | atom i A lo _ _ base =>
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      h.leibniz,h.kill base,zero_mul,zero_add,h.partial_comm lo]
  | add _ _ ih ig => rw [LinearMap.add_apply,LinearMap.add_apply,map_add,ih,ig]
  | scale _ ha ih =>
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      h.leibniz,h.kill ha,zero_mul,zero_add,ih]

end Direction
end StanleyM3.Pairing

