module
public import StanleyM3.M3.Cost

/-! Finite polynomial arithmetic at the first possible t-degree.
No localization or division by a coefficient of a series is needed. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial
variable {F G : R[X]} {n m : ℕ} {a b : R}

/-- Coefficients below n vanish, and the coefficient at n is a. -/
structure At (F : R[X]) (n : ℕ) (a : R) : Prop where
  dvd : X^n ∣ F
  coeff : F.coeff n = a

theorem at_order (F : R[X]) : At F F.natTrailingDegree F.trailingCoeff :=
  ⟨X_pow_dvd_iff.mpr (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h), rfl⟩

theorem at_zero (F : R[X]) : At F 0 (F.coeff 0) := ⟨by simp, rfl⟩

theorem at_one (h : F.coeff 0 = 0) : At F 1 (F.coeff 1) :=
  ⟨by rw [pow_one, X_dvd_iff]; exact h, rfl⟩

theorem At.add (hf : At F n a) (hg : At G n b) : At (F+G) n (a+b) :=
  ⟨dvd_add hf.dvd hg.dvd, by rw [coeff_add, hf.coeff, hg.coeff]⟩

theorem At.mul (hf : At F n a) (hg : At G m b) : At (F*G) (n+m) (a*b) := by
  refine ⟨by rw [pow_add]; exact mul_dvd_mul hf.dvd hg.dvd, ?_⟩
  rw [← hf.coeff, ← hg.coeff]
  obtain ⟨f, rfl⟩ := hf.dvd
  obtain ⟨g, rfl⟩ := hg.dvd
  rw [mul_mul_mul_comm, ← pow_add, coeff_X_pow_mul', coeff_X_pow_mul',
    coeff_X_pow_mul', ite_eq_left le_rfl, ite_eq_left le_rfl, ite_eq_left le_rfl,
    Nat.sub_self, Nat.sub_self, Nat.sub_self]
  simp [coeff_mul]

theorem At.nonzero (hf : At F n a) (ha : a ≠ 0) : F ≠ 0 :=
  fun e => ha (by rw [← hf.coeff, e, coeff_zero])

theorem At.order (hf : At F n a) (ha : a ≠ 0) : F.natTrailingDegree = n := by
  refine le_antisymm (natTrailingDegree_le_of_ne_zero (hf.coeff.trans_ne ha)) ?_
  exact le_of_not_gt fun h => trailingCoeff_ne_zero.mpr (hf.nonzero ha) (X_pow_dvd_iff.mp hf.dvd _ h)

theorem At.trail (hf : At F n a) (ha : a ≠ 0) : F.trailingCoeff = a := by
  rw [trailingCoeff, hf.order ha, hf.coeff]

theorem At.cancel_right (hf : At (F*G) n a) (hg : G.coeff 0 ≠ 0) :
    At F n (F.coeff n) ∧ F.coeff n * G.coeff 0 = a := by
  have hd := M3.cancel_cost hg hf.dvd
  exact ⟨⟨hd, rfl⟩, (M3.poly_edge (g := G) (X_pow_dvd_iff.mp hd)).symm.trans hf.coeff⟩

theorem At.factor_dvd (hf : At F n a) (ha : a ≠ 0) (h : X^m ∣ F*G) :
    a ∣ (F*G).coeff m := by
  by_cases hz : (F*G).coeff m = 0
  · rw [hz]; exact dvd_zero _
  have hh : At (F*G) m ((F*G).coeff m) := ⟨h, rfl⟩
  rw [← hh.trail hz, trailingCoeff_mul, hf.trail ha]
  exact dvd_mul_right _ _

theorem at_dvd_iff (hf : At F n a) (ha : a ≠ 0) :
    X^m ∣ F ↔ m ≤ n := by
  constructor
  · intro he
    exact le_of_not_gt fun h => ha (hf.coeff.symm.trans (X_pow_dvd_iff.mp he n h))
  exact fun h => dvd_trans (pow_dvd_pow _ h) hf.dvd

theorem prod_trail {α : Type} (s : Multiset α) (f : α → R[X]) :
    (s.map f).prod.trailingCoeff = (s.map fun x => (f x).trailingCoeff).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [trailingCoeff_eq_coeff_zero (show (1 : R[X]).coeff 0 ≠ 0 by simp)]
  | cons x s ih => rw [Multiset.map_cons, Multiset.prod_cons, trailingCoeff_mul,
      Multiset.map_cons, Multiset.prod_cons, ih]

theorem scalar_unit {c : ℚ} (hc : 0 < c) : IsUnit (MvPolynomial.C c : R) :=
  (isUnit_iff_ne_zero.mpr hc.ne').map _

theorem prime_scalar {c : ℚ} (hc : 0 < c) (hp : Prime a) : ¬ a ∣ MvPolynomial.C c :=
  fun h => hp.not_isUnit (isUnit_of_dvd_unit h (scalar_unit hc))

end StanleyM3.HighCol
