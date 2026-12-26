module
public import StanleyM3.HighCol.Rows

/-! A simple pole in a divided difference, proved by multiplication in R.
Among the factors whose leading form is proportional to P, differentiating
one loses one factor P. All the lost-factor terms have the same sign.
The other factors are regular at P and cannot make up that loss. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial
variable {α : Type} {f : α → R[X]} {s l h t : Multiset α} {x y z : α}
variable {U T D V : R[X]} {w j k : ℕ} {v P : R} {c e : ℚ}

def Hits (f : α → R[X]) (s : Multiset α) (x : α) (P : R) : Prop :=
  ∀ y ∈ s, ∃ c : ℚ, 0 < c ∧ At (f y-f x) 1 (MvPolynomial.C c * P)

theorem Hits.tail (h : Hits f (y ::ₘ s) x P) : Hits f s x P :=
  fun z hz => h z (Multiset.mem_cons_of_mem hz)

theorem Hits.product (h : Hits f s x P) :
    ∃ c : ℚ, 0 < c ∧ At (cross f s x) s.card (MvPolynomial.C c * P^s.card) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨1, one_pos, ?_⟩
    simp [cross]
    exact ⟨by simp, by simp⟩
  | @cons y s ih =>
    obtain ⟨a, ha, h1⟩ := h y (Multiset.mem_cons_self ..)
    obtain ⟨b, hb, h2⟩ := ih h.tail
    refine ⟨a*b, mul_pos ha hb, ?_⟩
    have hm := h1.mul h2
    rw [add_comm] at hm
    rw [cross_cons, Multiset.card_cons, map_mul, pow_succ', mul_mul_mul_comm]
    exact hm

theorem Hits.derivative (hx : Hits f s x P) (hz : Hits f s z P) (hne : s ≠ 0) :
    ∃ c : ℚ, 0 < c ∧ At (tangent f s x z) (s.card-1) (MvPolynomial.C c * P^(s.card-1)) := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | @cons y s ih =>
    rw [tangent_cons, Multiset.card_cons, Nat.add_sub_cancel]
    by_cases he : s = 0
    · subst s
      refine ⟨1, one_pos, ?_⟩
      simp [tangent, factors, cross]
      exact ⟨by simp, by simp⟩
    obtain ⟨a, ha, h1⟩ := hx y (Multiset.mem_cons_self ..)
    obtain ⟨b, hb, h2⟩ := ih hx.tail hz.tail he
    obtain ⟨c, hc, h3⟩ := hz.tail.product
    have hm := h1.mul h2
    have hn := Multiset.card_pos.mpr he
    rw [Nat.add_sub_of_le hn] at hm
    have hp : P * P^(s.card-1) = P^s.card := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [mul_mul_mul_comm, hp] at hm
    refine ⟨a*b+c, add_pos (mul_pos ha hb) hc, ?_⟩
    rw [map_add, map_mul, add_mul]
    exact hm.add h3

theorem pole_contradiction (hp : Prime P) (hc : 0 < c) (he : 0 < e)
    (hu : At U (j+1) (MvPolynomial.C c * P^(j+1)))
    (ht : At T j (MvPolynomial.C e * P^j))
    (hv : At V k v) (hn : ¬ P ∣ v)
    (hd : X^(j+k+1) ∣ U*D + T*V) : False := by
  have hm := ht.mul hv
  have hlow : X^(j+k) ∣ U*D := by
    have hl := dvd_trans (pow_dvd_pow X (Nat.le_succ _)) hd
    simpa only [add_sub_cancel_right] using dvd_sub hl hm.dvd
  have hc' : MvPolynomial.C c * P^(j+1) ≠ (0 : R) :=
    mul_ne_zero (scalar_unit hc).ne_zero (pow_ne_zero _ hp.ne_zero)
  have hdiv := dvd_trans (dvd_mul_left (P^(j+1)) (MvPolynomial.C c))
    (hu.factor_dvd hc' hlow)
  have hzero := X_pow_dvd_iff.mp hd _ (Nat.lt_succ_self _)
  rw [coeff_add, hm.coeff] at hzero
  have he' : P^(j+1) ∣ MvPolynomial.C e * P^j * v := by
    have hh : P^(j+1) ∣ (U*D).coeff (j+k) + MvPolynomial.C e * P^j * v := by
      rw [hzero]; exact dvd_zero _
    simpa only [add_sub_cancel_left] using dvd_sub hh hdiv
  rw [pow_succ, mul_comm (MvPolynomial.C e), mul_assoc] at he'
  have hk := (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp he'
  exact hn ((hp.dvd_mul.mp hk).resolve_left (prime_scalar he hp))

/-- The pole test works for distinct row labels and for two occurrences of
an identical label. No multiplicity constraint on the remaining rows enters. -/
theorem Rows.pole (q : Rows f l h w) (hl : l = x ::ₘ z ::ₘ t)
    {s b : Multiset α} (hh : h = s+b) (hp : Prime P) (hs : s ≠ 0)
    (hx : Hits f s x P) (hz : Hits f s z P)
    (hn : ¬ P ∣ (cross f b z).trailingCoeff) : False := by
  obtain ⟨c, hc, hu⟩ := hx.product
  obtain ⟨e, he, ht⟩ := hx.derivative hz hs
  obtain ⟨g, hg, hw⟩ := hz.product
  have hv := q.nonzero z (by rw [hl]; simp)
  have hn' := q.order z (by rw [hl]; simp)
  rw [hh, cross_add] at hv hn'
  rw [natTrailingDegree_mul (left_ne_zero_of_mul hv) (right_ne_zero_of_mul hv),
    hw.order (mul_ne_zero (scalar_unit hg).ne_zero (pow_ne_zero _ hp.ne_zero))] at hn'
  have hd := q.divided x z t hl
  rw [hh, tangent_add, ← hn'] at hd
  have hs' := Multiset.card_pos.mpr hs
  have hcard : s.card = s.card-1+1 := (Nat.sub_add_cancel hs').symm
  rw [hcard] at hu
  apply pole_contradiction hp hc he hu ht (at_order _) hn
    (D := tangent f b x z)
  rwa [show s.card-1+(cross f b z).natTrailingDegree+1 =
    s.card+(cross f b z).natTrailingDegree by omega]

end StanleyM3.HighCol
