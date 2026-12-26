module
public import StanleyM3.M3.Inject
public import StanleyM3.M3.CutRows
public import StanleyM3.Path.Variation

/-! Ordinary degree after identifying the low labels with ξ v^i.
Here p₀ is ξ and p₁ is v, so the original weight grading is unchanged.
When d = 1 no positive label is identified. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol

open Polynomial RTree M3
open MvPolynomial (pderiv pderiv_mul constantCoeff)
open HFT.High (barR bar_p)

variable {d i j r n a h : ℕ} {F G : R} {x y : RTree}

def low (d i : ℕ) : R := if i < d then p 0 * p 1 ^ i else p i

def cost (d : ℕ) : R →ₐ[ℚ] R[X] :=
  MvPolynomial.aeval fun i => C (low d i) * X

def part (d n : ℕ) (F : R) := (cost d F).coeff n

theorem cost_p (d i : ℕ) : cost d (p i) = C (low d i) * X := MvPolynomial.aeval_X .. 

theorem pure_low (d i : ℕ) : Pure i (low d i) := by
  rw [low]
  split
  · simp only [Pure, map_mul, wt_p, pow_zero, mul_one, map_pow, pow_one, mul_pow]
    ring
  exact wt_p i

theorem cost_rule (d i : ℕ) : Pure i ((cost d (p i)).coeff 1) ∧
    cost d (p i) = C ((cost d (p i)).coeff 1) * X := by
  rw [cost_p, coeff_mul_X, coeff_C_zero]
  exact ⟨pure_low d i, rfl⟩

theorem graded (d : ℕ) : Graded (cost d) := by
  intro i n
  by_cases h : n = 1
  · subst n
    exact (cost_rule d i).1
  have hz : (cost d (p i)).coeff n = 0 := by
    rw [cost_p, ← pow_one (X : R[X]), coeff_C_mul_X_pow, ite_eq_right h]
  simp [hz, Pure]

theorem layer_part (d n : ℕ) (F : R) (i : ℕ) :
    layer (part d n F) i = part d n (layer F i) := (graded d).comm F n i

theorem part_degree (d n : ℕ) (F : R) :
    (wt (part d n F)).natDegree ≤ (wt F).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  change layer _ _ = _
  rw [layer_part, show layer F i = 0 from coeff_eq_zero_of_natDegree_lt hi,
    part, map_zero, coeff_zero]

theorem part_zero (d : ℕ) (F : R) :
    part d 0 F = MvPolynomial.C (constantCoeff F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [part, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add F G h k =>
    rw [part, map_add, coeff_add, map_add, map_add]
    exact congrArg₂ (· + ·) h k
  | mul_X F i _ =>
    rw [part, map_mul, cost_p, ← mul_assoc, coeff_mul_X_zero, map_mul,
      MvPolynomial.constantCoeff_X, mul_zero, map_zero]

theorem part_sub (d n : ℕ) (F G : R) :
    part d n (F-G) = part d n F - part d n G := by simp [part]

theorem part_add (d n : ℕ) (F G : R) :
    part d n (F+G) = part d n F + part d n G := by simp [part]

theorem part_mul_p (d n : ℕ) (F : R) (i : ℕ) :
    part d (n+1) (F * p i) = part d n F * low d i := by
  rw [part, map_mul, cost_p, ← mul_assoc, coeff_mul_X, coeff_mul_C]
  rfl

theorem deriv_low (hd : 0 < d) (hr : d ≤ r) (i : ℕ) :
    pderiv r (low d i) = if i = r then 1 else 0 := by
  rw [low]
  split
  · next hi =>
    by_cases h : i = 0
    · subst i
      rw [pow_zero, mul_one, p, MvPolynomial.pderiv_X_of_ne (by omega), ite_eq_right (by omega)]
    rw [pderiv_mul, p, p, MvPolynomial.pderiv_X_of_ne (by omega), MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne (by omega), mul_zero, mul_zero, zero_mul, add_zero,
      ite_eq_right (by omega)]
  by_cases h : i = r
  · subst i
    rw [p, MvPolynomial.pderiv_X_self, ite_eq_left rfl]
  rw [p, MvPolynomial.pderiv_X_of_ne h, ite_eq_right h]

theorem deriv_part (hd : 0 < d) (hr : d ≤ r) (n : ℕ) (F : R) :
    pderiv r (part d (n+1) F) = part d n (pderiv r F) := by
  induction F using MvPolynomial.induction_on generalizing n with
  | C a => simp [part, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add F G ih hg =>
    rw [part_add, map_add, ih, hg, map_add, part_add]
  | mul_X F i ih =>
    rw [part_mul_p, pderiv_mul, deriv_low hd hr, pderiv_mul]
    have hh : pderiv r (part d n F) * low d i = part d n (pderiv r F * p i) := by
      cases n with
      | zero => simp [part_zero, p]
      | succ n => rw [ih, part_mul_p]
    rw [hh]
    by_cases h : i = r
    · subst i
      rw [ite_eq_left rfl, mul_one, MvPolynomial.pderiv_X_self, mul_one, part_add]
    rw [ite_eq_right h, mul_zero, add_zero, MvPolynomial.pderiv_X_of_ne h, mul_zero, add_zero]

end StanleyM3.HighCol
