module
public import StanleyM3.Obstruction.Grid

/-! The omitted smaller-forest term at weights W ≤ s. A reversed
homogeneous sum lets us evaluate the truncation without coefficient
divisions or a rational function substitution. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Finset Polynomial
open scoped Polynomial.Bivariate

section
variable {A : Type*} [CommRing A]

def rev (f : ℕ → A) (m : ℕ) (u : A) : A :=
  ∑ d ∈ range (m+1), f d * u^(m-d)

theorem rev_one (f : ℕ → A) (m : ℕ) : rev f m 1 = ∑ d ∈ range (m+1), f d := by
  simp [rev]

theorem rev_succ (f : ℕ → A) (m : ℕ) (u : A) :
    rev f (m+1) u = rev f m u * u + f (m+1) := by
  rw [rev,rev,sum_range_succ,Nat.sub_self,pow_zero,mul_one,Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [show m+1-i=m-i+1 by have := mem_range.mp hi; omega,pow_succ,mul_assoc]

theorem rev_top {f : ℕ → A} {m : ℕ} (hf : ∀ d < m, f d = 0) (u : A) :
    rev f m u = f m := by
  rw [rev,sum_eq_single_of_mem m (mem_range.mpr (by omega)),Nat.sub_self,pow_zero,mul_one]
  intro i hi hne
  rw [hf i (by have := mem_range.mp hi; omega),zero_mul]

theorem rev_linear {f g : ℕ → A} {h : A} (hf : g 0 = f 0)
    (hg : ∀ d, g (d+1) = f (d+1) + f d * h) (m : ℕ) (u : A) :
    rev g (m+1) u = rev f m u * (u+h) + f (m+1) := by
  have hh : rev g (m+1) u = rev f (m+1) u + rev f m u * h := by
    rw [rev,rev,rev,sum_range_succ',sum_range_succ' _ (m+1),hf,Finset.sum_mul]
    simp only [hg,add_mul,Nat.add_sub_add_right,sum_add_distrib]
    simp_rw [mul_right_comm (f _) h]
    ring
  rw [hh,rev_succ]
  ring

theorem rev_binomial (a B : A) (m : ℕ) (u : A) :
    rev (fun d => a * B^d * (m.choose d : A)) m u = a * (B+u)^m := by
  rw [rev,add_pow,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem rev_add (f g : ℕ → A) (m : ℕ) (u : A) :
    rev (fun d => f d + g d) m u = rev f m u + rev g m u := by
  simp only [rev,add_mul,sum_add_distrib]

/-- Evaluate the reversed identity at 1 and at −h. -/
theorem reverse_identity {f g : ℕ → A} {h : A} (hf : g 0 = f 0)
    (hg : ∀ d, g (d+1) = f (d+1) + f d * h) {m : ℕ} {a B : A}
    (hz : ∀ d < m+1, g d + a * B^d * ((m+1).choose d : A) = 0) :
    (1+h) * (∑ d ∈ range (m+1), f d) = a * ((B-h)^(m+1) - (B+1)^(m+1)) := by
  let F := fun d => g d + a * B^d * ((m+1).choose d : A)
  have he : rev F (m+1) 1 = rev F (m+1) (-h) :=
    (rev_top hz _).trans (rev_top hz _).symm
  unfold F at he
  rw [rev_add,rev_add,rev_binomial,rev_binomial,rev_linear hf hg,rev_linear hf hg,
    rev_one,neg_add_cancel,mul_zero,zero_add,← sub_eq_add_neg] at he
  linear_combination he

end

variable {w : Window} {ν : Exp} {D : R} {d i : ℕ}

theorem marked_lower (w : Window) (ν : Exp) (hd : 0 < d) (hi : i ≤ d) :
    orig ν + (w.a-w.k) ≤ orig (marked w ν d i) := by
  have hh := marked_weight w ν hi
  have hf := Nat.mul_le_mul_left w.k hi
  have hk := w.half
  have h₁ : w.a-w.k ≤ (w.a-w.k)*d := Nat.le_mul_of_pos_right _ hd
  rw [Nat.sub_mul] at h₁
  have h₂ := Nat.mul_le_mul_right d (show w.k ≤ w.a by omega)
  omega

theorem minor_pick (hD : (wt D).natDegree ≤ w.s) (hW : w.k ≤ orig ν)
    (hd : 0 < d) (hi : i ≤ d) : pick w ν D d i = 0 := by
  by_contra hne
  have he := coeff_weight_le hD (show D.coeff (marked w ν d i) ≠ 0 from hne)
  have hl := marked_lower w ν hd hi
  have := w.sa
  omega

theorem minor_power (hν : clean w ν) (hD : (wt D).natDegree ≤ w.s) (hW : w.k ≤ orig ν)
    (m d : ℕ) :
    rowPoly w ν (D * (p w.a + factor w w.ε)^m) d =
      C (C (D.coeff ν)) * (Y+marker w.ε)^d * (m.choose d : ℚ[X][Y]) := by
  induction m generalizing d with
  | zero =>
    rw [pow_zero,mul_one]
    cases d with
    | zero => simp [row_const]
    | succ d =>
      rw [row_zero (fun i hi => minor_pick hD hW (by omega) hi)]
      simp
  | succ m ih =>
    rw [pow_succ,← mul_assoc]
    cases d with
    | zero => rw [row_base_zero hν,ih]; simp
    | succ d =>
      rw [row_base hν,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

end StanleyM3.Obstruction
