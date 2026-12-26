module
public import StanleyM3.Connected.Chain

/-! Simultaneous divisibility through the second marked derivative.
At positive scale, multiplication on the first possible layer uses
only the constant of the multiplier. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e b k n : ℕ} {l h u v : Multiset RTree} {x : RTree} {F G : R}

def Flat (r e k : ℕ) (F : R) : Prop := ∀ b ≤ 2, X^k ∣ J r e b F

theorem Flat.base (h : Flat r e k F) : X^k ∣ xi F := by simpa only [J_zero] using h 0 (by decide)

theorem Flat.zero (r e k : ℕ) : Flat r e k 0 := fun b _ => by simp

theorem Flat.mono (h : Flat r e k F) (hn : n ≤ k) : Flat r e n F :=
  fun b hb => dvd_lower (h b hb) hn

theorem Flat.add (h : Flat r e k F) (g : Flat r e k G) : Flat r e k (F+G) :=
  fun b hb => by rw [map_add]; exact dvd_add (h b hb) (g b hb)

theorem Flat.sub (h : Flat r e k F) (g : Flat r e k G) : Flat r e k (F-G) :=
  fun b hb => by rw [map_sub]; exact dvd_sub (h b hb) (g b hb)

theorem Flat.neg (h : Flat r e k F) : Flat r e k (-F) :=
  fun b hb => by rw [map_neg]; exact dvd_neg.mpr (h b hb)

theorem Flat.sum {ι : Type} {t : Finset ι} {f : ι → R}
    (hf : ∀ i ∈ t, Flat r e k (f i)) : Flat r e k (∑ i ∈ t, f i) := by
  intro b hb
  rw [map_sum]
  exact Finset.dvd_sum fun i hi => hf i hi b hb

theorem Flat.mul (h : Flat r e k F) (G : R) : Flat r e k (F*G) := by
  intro b hb
  interval_cases b
  · rw [J_zero,map_mul]; exact dvd_mul_of_dvd_left h.base _
  · rw [J_one_mul]
    exact dvd_add (dvd_mul_of_dvd_left (h _ (by decide)) _)
      (dvd_mul_of_dvd_left h.base _)
  · rw [J_two_mul]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (h _ (by decide)) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (h _ (by decide)) _) _))
      (dvd_mul_of_dvd_left h.base _)

theorem Flat.left (h : Flat r e k F) (G : R) : Flat r e k (G*F) :=
  by rw [mul_comm]; exact h.mul G

theorem Flat.smul (h : Flat r e k F) (n : ℕ) : Flat r e k (n • F) :=
  by rw [nsmul_eq_mul]; exact h.left n

theorem Flat.layer (h : Flat r e k F) (n : ℕ) : Flat r e k (StanleyM3.layer F n) := by
  intro b hb
  apply X_pow_dvd_iff.mpr
  intro i hi
  ext j
  rw [J_layer,X_pow_dvd_iff.mp (h b hb) i hi,coeff_zero]
  simp

theorem Flat.mul_coeff (h : Flat r e k F) (he : 0 < e) (hb : b ≤ 2) (G : R) :
    (J r e b (F*G)).coeff k = (J r e b F).coeff k * (xi G).coeff 0 := by
  interval_cases b
  · rw [J_zero,J_zero,map_mul,coeff_first_left h.base]
  · rw [J_one_mul,coeff_add,coeff_first_left (h 1 (by decide)),coeff_first_left h.base,
      J_constant he (by decide),mul_zero,add_zero]
  · rw [J_two_mul,coeff_add,coeff_add,coeff_first_left (h 2 (by decide)),
      coeff_first_left h.base,J_constant he (by decide),mul_zero,add_zero,
      two_mul,coeff_add,coeff_first_left (h 1 (by decide)),J_constant he (by decide),
      mul_zero,zero_add,add_zero]

theorem Flat.raise (h : Flat r e k F) (he : 0 < e) (hg : (xi G).coeff 0 = 0) :
    Flat r e (k+1) (F*G) := by
  intro b hb
  exact dvd_step (h.mul G b hb) (by rw [h.mul_coeff he hb,hg,mul_zero])

theorem Flat.cancel (h : Flat r e k F) (he : 0 < e) (hg : (xi G).coeff 0 ≠ 0)
    (hp : Flat r e (k+1) (F*G)) : Flat r e (k+1) F := by
  intro b hb
  apply dvd_step (h b hb)
  have hh := X_pow_dvd_iff.mp (hp b hb) k (Nat.lt_succ_self _)
  rw [h.mul_coeff he hb] at hh
  exact (mul_eq_zero.mp hh).resolve_right hg

theorem Flat.cancel_unit (h : Flat r e k (F*G)) (he : 0 < e)
    (hg : (xi G).coeff 0 ≠ 0) : Flat r e k F := by
  induction k with
  | zero => intro b hb; simp
  | succ k ih => exact (ih (h.mono (Nat.le_succ _))).cancel he hg h

theorem Flat.coeff_zero (h : Flat r e (k+1) F) (hb : b ≤ 2) :
    (J r e b F).coeff k = 0 := X_pow_dvd_iff.mp (h b hb) k (Nat.lt_succ_self _)

theorem Trial.columns (w : Trial a m s r e l h u v x) {j : ℕ} (hj : j ≤ m) :
    Flat r e (rowOrder x h) (col a l h u v j) := by
  intro b hb
  interval_cases b
  · exact w.low_zero j hj
  · exact w.first.1 j hj
  · exact w.second.1 j hj

end StanleyM3.Connected

