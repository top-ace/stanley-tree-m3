module
public import StanleyM3.HighCol.Distinct

/-! Recovering the multiset of normalized inter-class factors. Factors
arising within a class can be discarded because none is divisible by any
of the normalized forms. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial
open scoped Classical
variable {α : Type} {f : α → R[X]} {s l h t : Multiset α} {x y z : α}
variable {b : α → ℕ} {w : ℕ} {P Q : R}

def scaleDiff (b : α → ℕ) (x y : α) : ℚ := (b y : ℚ) - b x

def normalized (f : α → R[X]) (b : α → ℕ) (x y : α) :=
  form f (scaleDiff b x) x y

def FormOf (f : α → R[X]) (s : Multiset α) (b : α → ℕ) (P : R) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, b y ≠ b x ∧ P = normalized f b x y

def family (f : α → R[X]) (b : α → ℕ) (s : Multiset α) (x : α) :=
  (s.filter fun y => b y ≠ b x).map (normalized f b x)

structure Separated (f : α → R[X]) (s : Multiset α) (b : α → ℕ) : Prop where
  base : ∀ x ∈ s, ∀ y ∈ s, (f x).coeff 0 = (f y).coeff 0
  prime : ∀ P, FormOf f s b P → Prime P
  identify : ∀ P Q, FormOf f s b P → FormOf f s b Q → P ∣ Q → P = Q
  regular : ∀ P, FormOf f s b P → ∀ x ∈ s, ∀ y ∈ s, b y = b x →
    f y ≠ f x → ¬P ∣ (f y-f x).trailingCoeff

theorem normalized_symm (f : α → R[X]) (b : α → ℕ) (x y : α) :
    normalized f b y x = normalized f b x y := by
  unfold normalized form scaleDiff
  rw [← neg_sub (b y : ℚ) (b x : ℚ), inv_neg, map_neg, ← neg_sub ((f y).coeff 1)]
  ring

theorem Separated.minimum (a : Separated f s b) {c : ℕ} (hc : ∀ y ∈ s, c ≤ b y) :
    Extremal f s (fun x => b x = c) (fun y => (b y : ℚ) - c) := by
  have hsub (P : R) (h : Between f s (fun x => b x = c) (fun y => (b y : ℚ) - c) P) :
      FormOf f s b P := by
    obtain ⟨x, hx, y, hy, rfl, hn, rfl⟩ := h
    exact ⟨x, hx, y, hy, hn, rfl⟩
  refine ⟨a.base, ?_, fun P hp => a.prime P (hsub P hp),
    fun P Q hp hq => a.identify _ _ (hsub P hp) (hsub Q hq),
    fun P hp x hx y hy h1 h2 => a.regular _ (hsub P hp) x hx y hy (h2.trans h1.symm)⟩
  intro y hy hn
  exact sub_pos.mpr (Nat.cast_lt.mpr (lt_of_le_of_ne (hc y hy) (Ne.symm hn)))

theorem diff_nonzero (h : b y ≠ b x) : scaleDiff b x y ≠ 0 :=
  sub_ne_zero.mpr (Nat.cast_injective.ne h)

theorem diff_unit (h : b y ≠ b x) : IsUnit (MvPolynomial.C (scaleDiff b x y) : R) :=
  (isUnit_iff_ne_zero.mpr (diff_nonzero h)).map _

theorem normalize_eq (f : α → R[X]) (h : b y ≠ b x) :
    MvPolynomial.C (scaleDiff b x y) * normalized f b x y =
      (f y).coeff 1 - (f x).coeff 1 := by
  rw [normalized, form, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (diff_nonzero h), map_one, one_mul]

theorem Separated.trail (a : Separated f s b) (hx : x ∈ s) (hy : y ∈ s)
    (hd : b y ≠ b x) : (f y - f x).trailingCoeff =
      MvPolynomial.C (scaleDiff b x y) * normalized f b x y := by
  have hp := a.prime _ ⟨x, hx, y, hy, hd, rfl⟩
  have he : At (f y-f x) 1 (MvPolynomial.C (scaleDiff b x y) * normalized f b x y) := by
    rw [normalize_eq f hd, ← coeff_sub]
    exact at_one (by rw [coeff_sub, a.base x hx y hy, sub_self])
  exact he.trail (mul_ne_zero (diff_unit hd).ne_zero hp.ne_zero)

theorem Separated.factor (a : Separated f s b) (hx : x ∈ s) (hh : ∀ y ∈ h, y ∈ s)
    (he : ∀ y ∈ h, f y ≠ f x) :
    ∃ Z, (cross f h x).trailingCoeff = (family f b h x).prod * Z ∧
      ∀ P, FormOf f s b P → ¬P ∣ Z := by
  induction h using Multiset.induction_on with
  | empty =>
    refine ⟨1, ?_, fun P hp => (a.prime P hp).not_dvd_one⟩
    simp [family, cross, trailingCoeff_eq_coeff_zero (show (1 : R[X]).coeff 0 ≠ 0 by simp)]
  | @cons y t ih =>
    obtain ⟨Z, hZ, hn⟩ := ih (fun y hy => hh _ (Multiset.mem_cons_of_mem hy))
      (fun y hy => he _ (Multiset.mem_cons_of_mem hy))
    have hy := hh y (Multiset.mem_cons_self ..)
    rw [cross_cons, trailingCoeff_mul, hZ]
    by_cases h : b y = b x
    · refine ⟨(f y-f x).trailingCoeff * Z, ?_, ?_⟩
      · simp only [family, Multiset.filter_cons, ne_eq, h, not_true, ↓reduceIte, zero_add]
        ring
      intro P hp hd
      exact hn P hp (((a.prime _ hp).dvd_mul.mp hd).resolve_left
        (a.regular _ hp x hx y hy h (he _ (Multiset.mem_cons_self ..))))
    refine ⟨MvPolynomial.C (scaleDiff b x y) * Z, ?_, ?_⟩
    · simp only [family, Multiset.filter_cons, ne_eq, h, not_false_eq_true, ↓reduceIte,
        Multiset.singleton_add, Multiset.map_cons, Multiset.prod_cons, a.trail hx hy h]
      ring
    intro P hp hd
    exact hn P hp (((a.prime _ hp).dvd_mul.mp hd).resolve_left (fun hc =>
      (a.prime _ hp).not_isUnit (isUnit_of_dvd_unit hc (diff_unit h))))

end StanleyM3.HighCol
