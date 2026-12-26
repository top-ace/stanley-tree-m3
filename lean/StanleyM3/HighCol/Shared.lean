module
public import StanleyM3.HighCol.RayInterval

/-! Exclusion of disjoint least labels. In the low-weight case compare
the rays at 0 and 1, or remove the extra linear factor at −1. In the
high-weight case the two allowed radial degrees cannot have a double
zero at the nonzero point u = 1. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree
open M3 (Free Book)
variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z β α : ℚ}
variable {l h u v : Multiset RTree}

theorem mono_value {F : ℚ[X]} (hf : X^m ∣ F) (hd : F.natDegree ≤ m) :
    F.eval 1 = F.coeff m := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_eq_single_of_mem m
    (Finset.mem_range.mpr (Nat.lt_succ_self _)), one_pow, mul_one]
  intro j hj hn
  have := Finset.mem_range.mp hj
  rw [X_pow_dvd_iff.mp hf _ (by omega), zero_mul]

theorem no_double_root {F : ℚ[X]} (hf : X^(m-1) ∣ F) (hd : F.natDegree ≤ m)
    (he : F.eval 1 = 0) (ht : (derivative F).eval 1 = 0) : F = 0 := by
  obtain ⟨G, rfl⟩ := hf
  by_cases hg : G = 0
  · rw [hg, mul_zero]
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hg, natDegree_X_pow] at hd
  rw [eval_mul, eval_pow, eval_X, one_pow, one_mul] at he
  rw [derivative_mul, eval_add, eval_mul, he, mul_zero, zero_add, eval_mul, eval_pow, eval_X,
    one_pow, one_mul] at ht
  have hz : (derivative G).natDegree = 0 := by rw [natDegree_derivative]; omega
  rw [eq_C_of_natDegree_eq_zero hz, eval_C] at ht
  have h0 : derivative G = 0 := by rw [eq_C_of_natDegree_eq_zero hz, ht, map_zero]
  rw [eq_C_of_derivative_eq_zero h0, eval_C] at he
  rw [eq_C_of_derivative_eq_zero h0, he, map_zero, mul_zero]

theorem low_absent (q : M3.Comparison a m s c l h u v)
    (b : Book a m s k l h u v d m ε 0) (hk : d k = 1) (hs : m*k ≤ s)
    (he : labels k l - labels k h = C α) (hn : α ≠ 0) : False := by
  have hv := dvd_sub (focus_low q.toPair b hk hs 1) (focus_low q.toPair b hk hs 0)
  rw [focus_section q b hk, focus_section q b hk, add_sub_add_right_eq_sub] at hv
  simp only [Nat.cast_zero, zero_mul, map_zero, add_zero, one_mul] at hv
  have hd := (natDegree_sub_le ..).trans (max_le
    (section_degree q.toPair b hk 1) (section_degree q.toPair b hk 0))
  have hh := mono_value hv hd
  have hm := q.three
  rw [eval_sub, section_eval q.toPair b hk he, section_eval q.toPair b hk he,
    coeff_sub, section_top q.toPair b hk he, section_top q.toPair b hk he,
    zero_pow (show m ≠ 0 by omega), add_zero, one_pow, mul_one, mul_zero, sub_zero,
    one_add_one_eq_two, sub_eq_iff_eq_add, ← mul_two] at hh
  have hpow : (2:ℚ)^1 < 2^m := pow_lt_pow_right₀ (by decide) (by omega)
  rw [pow_one] at hpow
  exact hpow.ne' (mul_left_cancel₀ hn hh)

theorem low_present (q : M3.Comparison a m s c l h u v)
    (b : Book a m s k l h u v d m ε 1) (hk : d k = 1) (hs : m*k ≤ s)
    (he : labels k l - labels k h = C α) (hn : α ≠ 0) : False := by
  let D := C (minorValue a k ε d m u v)
  let T := sectionPoly a k ε d m l h (-1)
  have hm := q.three
  have hv := focus_low q.toPair b hk hs (-1)
  rw [focus_section q b hk] at hv
  have hpow : (1-X : ℚ[X])^m = (1-X)*(1-X)^(m-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hx : 1 + C (((1:ℕ):ℚ)*(-1))*X = (1-X : ℚ[X]) := by simp [sub_eq_add_neg]
  have hlow : X^m ∣ T + D * (1-X)^(m-1) := by
    apply strip_linear (((1:ℕ):ℚ)*(-1))
    rw [hx, mul_add, mul_left_comm _ D, ← hpow]
    rwa [hx] at hv
  have hdeg : (D*(1-X)^(m-1)).natDegree < m := by
    have hb : (1-X : ℚ[X]).natDegree ≤ 1 := (natDegree_sub_le ..).trans (max_le (by simp) (by simp))
    apply natDegree_mul_le.trans_lt
    have hh := natDegree_pow_le (p := (1-X:ℚ[X])) (n := m-1)
    have hi := Nat.mul_le_mul_left (m-1) hb
    rw [show D.natDegree = 0 from natDegree_C _]
    omega
  have hh := mono_value hlow ((natDegree_add_le ..).trans
    (max_le (section_degree q.toPair b hk (-1)) hdeg.le))
  rw [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self,
    zero_pow (show m-1 ≠ 0 by omega), mul_zero, add_zero, coeff_add,
    coeff_eq_zero_of_natDegree_lt hdeg, add_zero] at hh
  unfold T at hh
  rw [section_eval q.toPair b hk he, section_top q.toPair b hk he,
    add_neg_cancel, zero_pow (show m ≠ 0 by omega), mul_zero] at hh
  exact mul_ne_zero hn (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) hh.symm

theorem large_weight (q : M3.Comparison a m s c l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (hs : s < m*k)
    (he : labels k l - labels k h = C α) (hn : α ≠ 0) : False := by
  have ha := labels_room q.toPair he hn
  have ht := section_eval q.toPair b hk he (-1)
  rw [add_neg_cancel, zero_pow (show m ≠ 0 by have := q.three; omega), mul_zero] at ht
  have hz := no_double_root (section_high q b hk ha hs (-1)) (section_degree q.toPair b hk (-1))
    ht (section_derivative q.toPair b hk)
  have hh := section_top q.toPair b hk he (-1)
  rw [hz, coeff_zero] at hh
  exact mul_ne_zero hn (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) hh.symm

theorem shared_label (q : M3.Comparison a m s c l h u v) (hmin : Least a k (l+h))
    (b : Book a m s k l h u v (labelCost a k) w ε η) :
    ∃ x ∈ l, ∃ y ∈ h, label k x = label k y := by
  by_contra! hn0
  have hd : ∀ x ∈ l, ∀ y ∈ h, label k y ≠ label k x := fun x hx y hy => Ne.symm (hn0 x hx y hy)
  have hw := disjoint_weight q.toPair hmin b hd
  subst w
  have hk := label_at hmin.pos hmin.half
  have he := labels_constant q.toPair b hk
  have hn := constant_ne q.exists_left hd he
  rcases le_or_gt (m*k) s with hs | hs
  · have := b.eta
    rcases (show η=0 ∨ η=1 by omega) with rfl | rfl
    · exact low_absent q b hk hs he hn
    exact low_present q b hk hs he hn
  exact large_weight q b hk hs he hn

end StanleyM3.HighCol
