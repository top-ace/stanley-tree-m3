module
public import StanleyM3.Many.Setup

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

def Van (n : ℕ) (p : T) : Prop := X^n ∣ p

structure Term (n : ℕ) (p : T) (t : ℚ) : Prop where
  low : Van n p
  coeff : p.coeff n=t

variable {p q r' v w z : T} {s t : ℚ}

theorem Van.dvd (h : Van n p) : X^n ∣ p := h

theorem Van.zero (n : ℕ) : Van n 0 := dvd_zero _

theorem Van.bottom (p : T) : Van 0 p := by simp [Van]

theorem Van.down (h : Van n p) (he : k ≤ n) : Van k p :=
  (pow_dvd_pow X he).trans h.dvd

theorem Van.at_zero (h : Van n p) (he : k < n) : p.coeff k = 0 :=
  X_pow_dvd_iff.mp h.dvd k he

theorem Van.add (h : Van n p) (h' : Van n q) : Van n (p+q) := dvd_add h.dvd h'.dvd

theorem Van.sub (h : Van n p) (h' : Van n q) : Van n (p-q) := dvd_sub h.dvd h'.dvd

theorem Van.opp (h : Van n p) : Van n (-p) := dvd_neg.mpr h.dvd

theorem Van.symm (h : Van n (p-q)) : Van n (q-p) := by simpa only [neg_sub] using h.opp

theorem Van.trans (h : Van n (p-q)) (h' : Van n (q-v)) : Van n (p-v) := by
  simpa only [sub_add_sub_cancel] using h.add h'

theorem Van.right (h : Van n p) (q : T) : Van n (p*q) := dvd_mul_of_dvd_left h.dvd _

theorem Van.left (h : Van n p) (q : T) : Van n (q*p) := dvd_mul_of_dvd_right h.dvd _

theorem Van.mul (h : Van n p) (h' : Van k q) : Van (n+k) (p*q) := by
  rw [Van,pow_add];exact mul_dvd_mul h.dvd h'.dvd

theorem Van.scale (h : Van n p) (k : ℕ) : Van (k+n) (X^k*p) :=
  (show Van k (X^k) from dvd_refl _).mul h

theorem Van.unscale (h : Van (k+n) (X^k*p)) : Van n p := by
  rw [Van,pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp h

theorem Van.step (h : Van n p) (he : p.coeff n=0) : Van (n+1) p := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hh
  · exact he
  exact h.at_zero hh

theorem Van.same (h : Van n (p-q)) (he : k<n) : p.coeff k=q.coeff k :=
  sub_eq_zero.mp (by rw [← coeff_sub]; exact h.at_zero he)

theorem Van.kill (h : Van n p) (he : p.natDegree < n) : p=0 := by
  ext i
  rw [coeff_zero]
  by_cases hi : i<n
  · exact h.at_zero hi
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem Van.sum {ι : Type} {f : ι → T} {S : Finset ι}
    (h : ∀ i ∈ S, Van n (f i)) : Van n (∑ i ∈ S,f i) :=
  Finset.dvd_sum (fun i hi => (h i hi).dvd)

theorem Van.prod {ι : Type} {f : ι → T} {S : Finset ι} {k : ι → ℕ}
    (h : ∀ i ∈ S, Van (k i) (f i)) : Van (∑ i ∈ S,k i) (∏ i ∈ S,f i) := by
  rw [Van,← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ (fun i hi => (h i hi).dvd)

end StanleyM3.Many
