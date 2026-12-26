module
public import StanleyM3.HighCol.LabelPoly

/-! At z = −1 the translated branch factors vanish through first order.
Taking the derivative along the ray leaves m−1 such factors, so the
derivative of the cost-m section vanishes at u = 1. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open M3 (Free Book)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z β α : ℚ}
variable {l h u v : Multiset RTree} {x : RTree}

def radial (a k ε : ℕ) (Z : ℚ) (F : R) : R :=
  MvPolynomial.C (-(1+ε*Z)) * pderiv a F + MvPolynomial.C Z * pderiv (a-k) F

theorem radial_add (a k ε : ℕ) (Z : ℚ) (F G : R) :
    radial a k ε Z (F+G) = radial a k ε Z F + radial a k ε Z G := by
  simp only [radial, map_add]
  ring

theorem radial_sub (a k ε : ℕ) (Z : ℚ) (F G : R) :
    radial a k ε Z (F-G) = radial a k ε Z F - radial a k ε Z G := by
  simp only [radial, map_sub]
  ring

theorem radial_mul (a k ε : ℕ) (Z : ℚ) (F G : R) :
    radial a k ε Z (F*G) = radial a k ε Z F * G + F * radial a k ε Z G := by
  simp only [radial, pderiv_mul]
  ring

theorem ray_C (a k ε : ℕ) (Z q : ℚ) : ray a k ε Z (MvPolynomial.C q) = C q := by
  simp [ray]

theorem radial_p (hp : 0 < k) (hh : 2*k < a) (ε : ℕ) (Z : ℚ) (i : ℕ) :
    derivative (ray a k ε Z (p i)) = ray a k ε Z (radial a k ε Z (p i)) := by
  rw [radial, map_add, map_mul, map_mul, ray_C, ray_C]
  by_cases hi : i = a
  · subst i
    rw [ray_a, p, pderiv_X_self, pderiv_X_of_ne (by omega), map_one, map_zero,
      derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_zero, add_zero]
  by_cases hi' : i = a-k
  · subst i
    rw [ray_b hp hh, p, pderiv_X_self, pderiv_X_of_ne (by omega), map_one, map_zero,
      derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_zero, zero_add]
  rw [ray_p, ite_eq_right hi, ite_eq_right hi', p, pderiv_X_of_ne hi, pderiv_X_of_ne hi']
  split <;> simp

theorem derivative_ray (hp : 0 < k) (hh : 2*k < a) (ε : ℕ) (Z : ℚ) (F : R) :
    derivative (ray a k ε Z F) = ray a k ε Z (radial a k ε Z F) := by
  induction F using MvPolynomial.induction_on with
  | C q => simp [radial]
  | add F G hf hg => rw [radial_add, map_add, map_add, map_add, hf, hg]
  | mul_X F i ih =>
    rw [radial_mul, map_mul, derivative_mul, ih, radial_p hp hh, map_add, map_mul, map_mul]

theorem radial_part (hd : Free a k d) (ε : ℕ) (Z : ℚ) (F : R) (n : ℕ) :
    radial a k ε Z (M3.part d n F) = M3.part d n (radial a k ε Z F) := by
  have hc (q : ℚ) : M3.cost d (MvPolynomial.C q) = C (MvPolynomial.C q) := by
    simp [M3.cost, algebraMap_apply, MvPolynomial.algebraMap_eq]
  simp only [radial, M3.part, Pairing.cost_partial, hd.x, hd.z, Nat.zero_le, ↓reduceIte,
    Nat.sub_zero, map_add, map_mul, hc, coeff_add, coeff_C_mul]

theorem radial_beam (hd : Free a k d) (ε : ℕ) (Z : ℚ) (F : R) (n : ℕ) :
    (beam a k ε d Z (radial a k ε Z F)).coeff n = derivative ((beam a k ε d Z F).coeff n) := by
  rw [beam_coeff, beam_coeff, derivative_ray hd.pos hd.half, radial_part hd]

theorem branch_double (hd : Free a k d) (hk : d k = 1) (hx : x.order = a)
    (hn : number x (a-k) = ε) :
    X^2 ∣ travel (-(ε : ℚ)) (beam a k ε d (-1) x.Q) := by
  obtain ⟨h1, h2⟩ := single_travel hd hk hx hn (-1) (-(ε : ℚ))
  apply X_pow_dvd_iff.mpr
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact X_dvd_iff.mp h1
  rw [h2, branchLin]
  ring

theorem forest_double (hd : Free a k d) (hk : d k = 1)
    (ha : ∀ x ∈ l, x.order = a) (hc : ∀ x ∈ l, number x (a-k) = ε) :
    X^(2*l.card) ∣ travel (-(ε : ℚ)) (beam a k ε d (-1) (forest l)) ∧
    X^(2*(l.card-1)) ∣ travel (-(ε : ℚ))
      (beam a k ε d (-1) (radial a k ε (-1) (forest l))) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    obtain ⟨hl, hr⟩ := ih (fun y hy => ha y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hc y (Multiset.mem_cons_of_mem hy))
    have hx := branch_double hd hk (ha x (Multiset.mem_cons_self ..)) (hc x (Multiset.mem_cons_self ..))
    rw [forest_cons, Multiset.card_cons, Nat.add_sub_cancel, Nat.mul_succ, pow_add, map_mul, map_mul,
      radial_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
    refine ⟨by rw [mul_comm (X^_ : ℚ[X])]; exact mul_dvd_mul hx hl,
      dvd_add (dvd_mul_of_dvd_right hl _) ?_⟩
    apply dvd_trans (pow_dvd_pow X (show 2*l.card ≤ 2 + 2*(l.card-1) by omega))
    rw [pow_add]
    exact mul_dvd_mul hx hr

theorem section_derivative (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) :
    (derivative (sectionPoly a k ε d m l h (-1))).eval 1 = 0 := by
  have hl := (forest_double b.free hk q.left
    (fun x hx => b.counts x (Multiset.mem_add.mpr (.inl hx)))).2
  have hr := (forest_double b.free hk q.right
    (fun x hx => b.counts x (Multiset.mem_add.mpr (.inr hx)))).2
  rw [q.lenL] at hl
  rw [q.lenR] at hr
  have he : X^m ∣ beam a k ε d (-1) (radial a k ε (-1) (M3.core l h)) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [radial_beam b.free, X_pow_dvd_iff.mp (beam_dvd a k ε (-1) b.big) i hi, map_zero]
  rw [sectionPoly, ← radial_beam b.free, ← travel_initial he (-(ε:ℚ)),
    M3.core, radial_sub, map_sub, map_sub]
  exact X_pow_dvd_iff.mp (dvd_sub hl hr) m (by have := q.three; omega)

end StanleyM3.HighCol
