module
public import StanleyM3.Three.ResidueSystem
public import StanleyM3.Obstruction.Jets

/-! Two exact equations place all paired layer differences on one
line. The parity obstruction then excludes three disjoint pairs. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Obstruction (skipCost skipCost_coeff)

def tail (t : ℕ) (F : R) := skipCost t (wt F)

def difference (t : ℕ) (x y : RTree) := tail t x.P - tail t y.P

theorem tail_coeff (t : ℕ) (F : R) (i : ℕ) : (tail t F).coeff i = layer F (t+i) :=
  skipCost_coeff ..

theorem difference_coeff (ha : Agree t x.P y.P) (i : ℕ) :
    layer x.P i - layer y.P i =
      if i < t then 0 else (difference t x y).coeff (i-t) := by
  split
  · next hi => rw [ha i hi,sub_self]
  next hi =>
    rw [difference,coeff_sub,tail_coeff,tail_coeff,Nat.add_sub_of_le (by omega)]

variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ : R}

theorem equal_minor (hn : ¬(A = F ∧ B = F)) (hx : X₁+X₂+X₃ = 0)
    (hy : Y₁+Y₂+Y₃ = 0) (hx' : A*X₁+B*X₂+F*X₃ = 0) (hy' : A*Y₁+B*Y₂+F*Y₃ = 0) :
    X₁ * Y₂ = Y₁ * X₂ := by
  by_cases h : A = F
  · apply mul_left_cancel₀ (sub_ne_zero.mpr (show B ≠ F from fun e => hn ⟨h,e⟩))
    linear_combination X₁ * hy' - Y₁ * hx' - X₁*F * hy + Y₁*F * hx
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination Y₂ * hx' - X₂ * hy' - Y₂*F * hx + X₂*F * hy

variable {x₁ x₂ x₃ y₁ y₂ y₃ : RTree}

theorem kernel_obstruction {S U V W : R[X]} (hn : ¬(A = F ∧ B = F))
    (hx₁ : x₁ ≠ y₁) (hx₂ : x₂ ≠ y₂) (hx₃ : x₃ ≠ y₃)
    (ho₁ : x₁.order = d) (ho₂ : x₂.order = d) (ho₃ : x₃.order = d)
    (hp₁ : y₁.order = d) (hp₂ : y₂.order = d) (hp₃ : y₃.order = d)
    (ha : Agree t x₁.P y₁.P) (hb : Agree t x₂.P y₂.P) (hf : Agree t x₃.P y₃.P)
    (p : System (d-t) t S A B F U V W (difference t x₁ y₁) (difference t x₂ y₂)
      (difference t x₃ y₃)) : False := by
  have h₀ i (hi : i < d) :
      (layer x₁.P i-layer y₁.P i) + (layer x₂.P i-layer y₂.P i) +
      (layer x₃.P i-layer y₃.P i) = 0 := by
    rw [difference_coeff ha,difference_coeff hb,difference_coeff hf]
    split
    · simp
    simpa only [coeff_add] using X_pow_dvd_iff.mp p.zero (i-t) (by omega)
  have h₁ i (hi : i < d) :
      A*(layer x₁.P i-layer y₁.P i) + B*(layer x₂.P i-layer y₂.P i) +
      F*(layer x₃.P i-layer y₃.P i) = 0 := by
    rw [difference_coeff ha,difference_coeff hb,difference_coeff hf]
    split
    · simp
    simpa only [coeff_add,coeff_C_mul] using X_pow_dvd_iff.mp p.recover (i-t) (by omega)
  exact no_collinear_pairs hx₁ hx₂ hx₃ ho₁ ho₂ ho₃ hp₁ hp₂ hp₃ h₀
    (fun i hi j hj => equal_minor hn (h₀ i hi) (h₀ j hj) (h₁ i hi) (h₁ j hj))

end StanleyM3.Three

