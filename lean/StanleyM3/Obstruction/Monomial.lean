module
public import StanleyM3.Obstruction.Window
public import StanleyM3.M3.Book
public import Mathlib.Data.Finsupp.Weight

/-! Original weights and assigned costs of actual monomials in the
ambient ring. The two free indices are a and a−k. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
open M3 (cost part cost_p)
open scoped Classical
abbrev Exp := ℕ →₀ ℕ
def orig : Exp →+ ℕ := Finsupp.weight id

variable {w : Window} {ν μ : Exp} {f g : R} {d i j k : ℕ}

theorem cost_monomial (c : ℕ → ℕ) (ν : Exp) (a : ℚ) :
    cost c (MvPolynomial.monomial ν a) =
      C (MvPolynomial.monomial ν a) * X^(Finsupp.weight c ν) := by
  induction ν using Finsupp.induction with
  | zero =>
    rw [← MvPolynomial.C_apply]
    simp [cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | single_add i n μ _ _ ih =>
    rw [MvPolynomial.monomial_single_add,map_mul,map_pow,cost_p,ih,
      map_mul,map_pow,map_add,Finsupp.weight_single,smul_eq_mul,mul_pow,
      ← pow_mul,mul_comm n (c i),pow_add]
    ring

theorem part_coeff (c : ℕ → ℕ) (d : ℕ) (f : R) (ν : Exp) :
    (part c d f).coeff ν = if Finsupp.weight c ν = d then f.coeff ν else 0 := by
  unfold part
  induction f using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [cost_monomial,coeff_C_mul_X_pow]
    by_cases he : μ = ν
    · subst μ; split <;> simp_all [eq_comm]
    simp only [MvPolynomial.coeff_monomial,ite_eq_right he]
    split <;> simp [he]
  | add f g hf hg =>
    rw [map_add,coeff_add]
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hf,hg]
    split <;> simp

theorem layer_coeff (f : R) (d : ℕ) (ν : Exp) :
    (layer f d).coeff ν = if orig ν = d then f.coeff ν else 0 :=
  part_coeff id d f ν

theorem coeff_weight_le (hf : (wt f).natDegree ≤ k) (h : f.coeff ν ≠ 0) : orig ν ≤ k := by
  apply le_trans _ hf
  apply le_natDegree_of_ne_zero
  intro he
  have hh := layer_coeff f (orig ν) ν
  rw [layer,he,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,ite_eq_left rfl] at hh
  exact h hh.symm

theorem coeff_weight_ge (hf : M3.Agree k f 0) (h : f.coeff ν ≠ 0) : k ≤ orig ν := by
  by_contra! he
  have hh := layer_coeff f (orig ν) ν
  rw [M3.agree_zero.mp hf _ he,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,ite_eq_left rfl] at hh
  exact h hh.symm

theorem orig_single (i j : ℕ) : orig (Finsupp.single i j) = i*j := by
  rw [orig,Finsupp.weight_single,smul_eq_mul,id_eq,mul_comm]

def clean (w : Window) (ν : Exp) : Prop := ν w.a = 0 ∧ ν (w.a-w.k) = 0
def marked (w : Window) (ν : Exp) (d i : ℕ) : Exp :=
  ν + Finsupp.single w.a (d-i) + Finsupp.single (w.a-w.k) i

def pick (w : Window) (ν : Exp) (f : R) (d i : ℕ) : ℚ :=
  f.coeff (marked w ν d i)

theorem Window.diff (w : Window) : w.a ≠ w.a-w.k := by
  have := w.pos
  have := w.ra
  omega

theorem Window.half (w : Window) : 2*w.k < w.a := by
  have := w.kr
  have := w.ra
  omega

theorem marked_weight (w : Window) (ν : Exp) (hi : i ≤ d) :
    orig (marked w ν d i) + w.k*i = orig ν + w.a*d := by
  rw [marked,map_add,map_add,orig_single,orig_single,Nat.mul_sub,Nat.sub_mul]
  have := Nat.mul_le_mul_left w.a hi
  have := Nat.mul_le_mul_right i (show w.k ≤ w.a by have := w.half; omega)
  omega

theorem marked_cost {c : ℕ → ℕ} (ha : c w.a = 0) (hz : c (w.a-w.k) = 0)
    (ν : Exp) (d i : ℕ) :
    Finsupp.weight c (marked w ν d i) = Finsupp.weight c ν := by
  rw [marked,map_add,map_add,Finsupp.weight_single,Finsupp.weight_single,ha,hz]
  simp

theorem marked_x (hν : clean w ν) (d i : ℕ) : marked w ν d i w.a = d-i := by
  simp [marked,hν.1,w.diff]

theorem marked_z (hν : clean w ν) (d i : ℕ) : marked w ν d i (w.a-w.k) = i := by
  simp [marked,hν.2,w.diff.symm]

theorem pick_zero (w : Window) (ν : Exp) (f : R) : pick w ν f 0 0 = f.coeff ν := by
  simp [pick,marked]

theorem pick_add (w : Window) (ν : Exp) (f g : R) (d i : ℕ) :
    pick w ν (f+g) d i = pick w ν f d i + pick w ν g d i := by
  simp only [pick,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]

theorem pick_sub (w : Window) (ν : Exp) (f g : R) (d i : ℕ) :
    pick w ν (f-g) d i = pick w ν f d i - pick w ν g d i := by
  simp only [pick,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]

theorem pick_x (w : Window) (ν : Exp) (f : R) (hi : i ≤ d) :
    pick w ν (f * p w.a) (d+1) i = pick w ν f d i := by
  have he : marked w ν (d+1) i = marked w ν d i + Finsupp.single w.a 1 := by
    unfold marked
    rw [show d+1-i=d-i+1 by omega,Finsupp.single_add]
    ac_rfl
  rw [pick,he,MvPolynomial.coeff_mul_X]
  rfl

theorem pick_x_zero (hν : clean w ν) (f : R) (d : ℕ) : pick w ν (f*p w.a) d d = 0 := by
  rw [pick,MvPolynomial.coeff_mul_X',ite_eq_right]
  simp [Finsupp.mem_support_iff,marked_x hν]

theorem pick_z (w : Window) (ν : Exp) (f : R) (d i : ℕ) :
    pick w ν (f * p (w.a-w.k)) (d+1) (i+1) = pick w ν f d i := by
  have he : marked w ν (d+1) (i+1) = marked w ν d i + Finsupp.single (w.a-w.k) 1 := by
    unfold marked
    rw [Nat.add_sub_add_right,Finsupp.single_add,← add_assoc]
  rw [pick,he,MvPolynomial.coeff_mul_X]
  rfl

theorem pick_z_zero (hν : clean w ν) (f : R) (d : ℕ) :
    pick w ν (f * p (w.a-w.k)) d 0 = 0 := by
  rw [pick,MvPolynomial.coeff_mul_X',ite_eq_right]
  simp [Finsupp.mem_support_iff,marked_z hν]

end StanleyM3.Obstruction
