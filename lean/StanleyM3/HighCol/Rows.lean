module
public import StanleyM3.HighCol.Divided

/-! Passing from an evaluated first weight to equal leading products and
a divisibility condition on the divided differences of every pair of rows. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial

variable {α : Type} {f : α → R[X]} {s l h t : Multiset α} {x y z : α}
variable {F G : R[X][X]} {A B : R[X]} {w : ℕ} {b P : R}

theorem prime_cross_iff (hp : Prime P) :
    P ∣ (cross f s x).trailingCoeff ↔ ∃ y ∈ s, P ∣ (f y-f x).trailingCoeff := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [cross, Multiset.map_zero, Multiset.prod_zero, trailingCoeff_eq_coeff_zero
      (show (1 : R[X]).coeff 0 ≠ 0 by simp)]
    simp [hp.not_dvd_one]
  | cons y s ih =>
    rw [cross_cons, trailingCoeff_mul, hp.dvd_mul, ih]
    simp [or_and_right, exists_or]

/-- A common vanishing order before evaluation, attained at the common root modulo t. -/
structure Signal (F : R[X][X]) (w : ℕ) (b : R) : Prop where
  dvd : C (X^w) ∣ F
  ne : (F.eval (C b)).coeff w ≠ 0

theorem Signal.neg (h : Signal F w b) : Signal (-F) w b :=
  ⟨by obtain ⟨Q, e⟩ := h.dvd; exact ⟨-Q, by rw [e]; ring⟩,
    by rw [eval_neg, coeff_neg, neg_ne_zero]; exact h.ne⟩

theorem eval_same_zero (F : R[X][X]) (h : A.coeff 0 = B.coeff 0) :
    (F.eval A).coeff 0 = (F.eval B).coeff 0 := by
  obtain ⟨G, e⟩ := sub_dvd_eval_sub A B F
  have hh := congrArg (fun g : R[X] => g.coeff 0) e
  rw [coeff_sub, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hh
  simp only [coeff_sub, h, sub_self, zero_mul, sub_eq_zero] at hh
  exact hh

theorem Signal.evaluate (hf : Signal F w b) (ha : A.coeff 0 = b) :
    At (F.eval A) w ((F.eval (C b)).coeff w) := by
  obtain ⟨H, rfl⟩ := hf.dvd
  rw [eval_mul, eval_C, eval_mul, eval_C]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  exact eval_same_zero _ (by rw [ha, coeff_C_zero])

theorem Signal.diff_dvd (hf : Signal F w b) (A B : R[X]) : X^w ∣ diff F A B := by
  obtain ⟨G, rfl⟩ := hf.dvd
  rw [diff_mul, eval_C, diff_C, zero_mul, add_zero]
  exact dvd_mul_right _ _

def difference (f : α → R[X]) (l h : Multiset α) (A B : R[X]) :=
  factors f l * C A - factors f h * C B

theorem difference_swap (f : α → R[X]) (l h : Multiset α) (A B : R[X]) :
    difference f h l B A = -difference f l h A B := by unfold difference; ring

theorem difference_eval (hx : x ∈ l) (f : α → R[X]) (h : Multiset α) (A B : R[X]) :
    (difference f l h A B).eval (-f x) = cross f h x * (-B) := by
  rw [difference, eval_sub, eval_mul, eval_mul, factors_eval, factors_eval, cross_zero f hx,
    eval_C, eval_C, zero_mul]
  ring

/-- The last field also applies to two equal values at distinct occurrences. -/
structure Rows (f : α → R[X]) (l h : Multiset α) (w : ℕ) : Prop where
  nonzero : ∀ x ∈ l, cross f h x ≠ 0
  order : ∀ x ∈ l, (cross f h x).natTrailingDegree = w
  common : ∀ x ∈ l, ∀ z ∈ l, (cross f h x).trailingCoeff = (cross f h z).trailingCoeff
  divided : ∀ x z t, l = x ::ₘ z ::ₘ t → X^w ∣ tangent f h x z

theorem rows_of_signal (hs : Signal (difference f l h A B) w b)
    (hb : B.coeff 0 ≠ 0) (hf : ∀ x ∈ l, (-f x).coeff 0 = b) : Rows f l h w := by
  have hb' : (-B).coeff 0 ≠ 0 := by rwa [coeff_neg, neg_ne_zero]
  let e := ((difference f l h A B).eval (C b)).coeff w
  have ne : e ≠ 0 := hs.ne
  have ht (x : α) (hx : x ∈ l) :
      At (cross f h x) w ((cross f h x).coeff w) ∧ (cross f h x).coeff w * (-B).coeff 0 = e := by
    have hh := hs.evaluate (hf x hx)
    rw [difference_eval hx] at hh
    exact hh.cancel_right hb'
  have hh (x : α) (hx : x ∈ l) : (cross f h x).coeff w ≠ 0 :=
    left_ne_zero_of_mul ((ht x hx).2.trans_ne ne)
  refine ⟨fun x hx => (ht x hx).1.nonzero (hh x hx),
    fun x hx => (ht x hx).1.order (hh x hx), ?_, ?_⟩
  · intro x hx z hz
    rw [(ht x hx).1.trail (hh x hx), (ht z hz).1.trail (hh z hz)]
    exact mul_right_cancel₀ hb' ((ht x hx).2.trans (ht z hz).2.symm)
  intro x z t he
  have hu := hs.diff_dvd (-f x) (-f z)
  rw [difference, he, diff_sub, diff_mul, diff_mul, diff_C, diff_C, mul_zero, mul_zero,
    zero_add, zero_add, eval_C, eval_C] at hu
  change X^w ∣ tangent f (x ::ₘ z ::ₘ t) x z * A - tangent f h x z * B at hu
  rw [tangent_zero, zero_mul] at hu
  apply M3.cancel_cost hb
  rw [show tangent f h x z * B = 0-(0-tangent f h x z*B) by ring]
  exact dvd_sub (dvd_zero _) hu

theorem Rows.separate (q : Rows f l h w) (hx : x ∈ l) (hy : y ∈ h) : f y ≠ f x := by
  intro e
  obtain ⟨t, he⟩ := Multiset.exists_cons_of_mem hy
  exact q.nonzero x hx (by rw [he, cross_cons, e, sub_self, zero_mul])

end StanleyM3.HighCol
