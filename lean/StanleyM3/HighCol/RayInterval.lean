module
public import StanleyM3.HighCol.Radial

/-! Original weights impose a lower bound on radial degree. The smaller
product contributes at most a scalar, independent of the chosen ray. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree
open M3 (Free Book)
variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z β α : ℚ}
variable {l h u v : Multiset RTree}

def minorValue (a k ε : ℕ) (d : ℕ → ℕ) (m : ℕ) (u v : Multiset RTree) : ℚ :=
  ((beam a k ε d 0 (M3.minor u v)).coeff m).coeff 0

theorem minor_scalar (q : M3.Comparison a m s c l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (Z : ℚ) :
    (beam a k ε d Z (M3.minor u v)).coeff m = C (minorValue a k ε d m u v) := by
  have hp := b.free.pos
  have hh := b.free.half
  have hm := q.three
  have hs := q.small_lt.trans q.smaller
  ext j
  by_cases hj : j = 0
  · subst j
    rw [coeff_C_zero, minorValue, beam_coeff, beam_coeff, ray_zero]
  rw [coeff_C, ite_eq_right hj]
  have h₁ := Nat.mul_le_mul_right k (show 1 ≤ m by omega)
  have h₂ := Nat.mul_le_mul_right (a-k) (Nat.pos_of_ne_zero hj)
  exact ray_upper b.free hk ε Z q.minor_high (by omega)

theorem minor_vanish (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (hs : s < m*k) :
    minorValue a k ε d m u v = 0 :=
  ray_upper b.free hk ε 0 q.minor_high (by omega)

theorem focus_section (q : M3.Comparison a m s c l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (Z : ℚ) :
    (beam a k ε d Z (M3.focus l h u v)).coeff m =
      (1 + C ((η:ℚ)*Z)*X)*sectionPoly a k ε d m l h Z +
      C (minorValue a k ε d m u v)*(1-X)^m := by
  have hm := minor_scalar q b hk Z
  rw [beam_coeff] at hm
  rw [beam_coeff, b.equation, map_add, map_mul, map_mul, map_pow, map_add,
    hm, ray_a, ray_origin b.free.pos b.free.half, ray_origin b.free.pos b.free.half, sectionPoly,
    beam_coeff, map_neg, map_add, map_one]
  ring

theorem focus_low (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (hs : m*k ≤ s) (Z : ℚ) :
    X^m ∣ (beam a k ε d Z (M3.focus l h u v)).coeff m := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have := Nat.mul_le_mul_right a (Nat.le_sub_one_of_lt hj)
  exact ray_lower b.free hk ε Z q.focus_low (by omega)

theorem focus_high (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (ha : m*k < a) (Z : ℚ) :
    X^(m-1) ∣ (beam a k ε d Z (M3.focus l h u v)).coeff m := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have h := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at h
  exact ray_lower b.free hk ε Z q.focus_low (by omega)

theorem strip_linear (c : ℚ) {F : ℚ[X]} (h : X^n ∣ (1+C c*X)*F) : X^n ∣ F := by
  have he : IsCoprime (X : ℚ[X]) (1+C c*X) := ⟨-C c, 1, by ring⟩
  exact he.pow_left.dvd_of_dvd_mul_left h

theorem section_high (q : M3.Comparison a m s c l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1)
    (ha : m*k < a) (hs : s < m*k) (Z : ℚ) :
    X^(m-1) ∣ sectionPoly a k ε d m l h Z := by
  have he := focus_high q.toPair b hk ha Z
  rw [focus_section q b hk, minor_vanish q.toPair b hk hs, map_zero, zero_mul, add_zero] at he
  exact strip_linear _ he

end StanleyM3.HighCol
