module
public import StanleyM3.Disjoint.Precision
public import Mathlib.Algebra.Polynomial.Bivariate

/-! Polarization in independent increments. Each direction may include
a nonzero constant multiplier, which disappears by coefficientwise
cancellation after the first derivative. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree
open Pairing (bracket)
open scoped Polynomial.Bivariate
variable {l h : Multiset RTree} {n k j m : ℕ}
variable {K : Type} [CommRing K]

theorem switched_coeff (F : K[X][Y]) (j i : ℕ) :
    ((Bivariate.swap F).coeff j).coeff i = (F.coeff i).coeff j := by
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hP,hQ]
  | monomial n a =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,coeff_monomial]
    split <;> simp_all

theorem switched_eval (F : K[X][Y]) (z : K) (j : ℕ) :
    ((Bivariate.swap F).coeff j).eval z = (F.eval (C z)).coeff j := by
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,coeff_add,eval_add,hP,hQ,eval_add,coeff_add]
  | monomial n a =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,eval_mul,eval_C,eval_pow,eval_X,
      eval_monomial,← map_pow,coeff_mul_C]

theorem bracket_coeff (l h : Multiset RTree) (F : RTree → K[X]) (j : ℕ) :
    (bracket l h F).coeff j = bracket l h (fun x => (F x).coeff j) := by
  have he (t : Multiset RTree) : (t.map F).sum.coeff j =
      (t.map (fun x => (F x).coeff j)).sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons x t ih => rw [Multiset.map_cons,Multiset.sum_cons,coeff_add,ih,Multiset.map_cons,
        Multiset.sum_cons]
  rw [bracket,coeff_sub,he,he]
  rfl

theorem linear_coeff (A B : K) (n : ℕ) :
    ((C A + C B * X)^(n+1)).coeff 1 = ((n+1:ℕ):K) * B * A^n := by
  have he := coeff_derivative ((C A + C B * X)^(n+1)) 0
  rw [derivative_pow_succ,derivative_add,derivative_C,derivative_C_mul,derivative_X,
    coeff_zero_eq_eval_zero,eval_mul,eval_mul,eval_C,eval_pow,eval_add,eval_C,eval_mul,
    eval_C,eval_X,zero_add,mul_one,eval_C] at he
  simp only [Nat.cast_zero,mul_zero,add_zero,zero_add,mul_one] at he
  rw [← he,Nat.cast_add,Nat.cast_one]
  ring

variable [IsDomain K] [CharZero K]
variable {F : K[X][Y]} {A B H : RTree → K[X]} {b : K}

theorem coefficient_dvd (he : ∀ z : ℕ, X^k ∣ F.eval (C (z:K))) (j : ℕ) :
    X^k ∣ F.coeff j := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hz : (Bivariate.swap F).coeff i = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective
      (show Function.Injective (Nat.cast : ℕ → K) from Nat.cast_injective))
    rintro _ ⟨z,rfl⟩
    change eval _ _ = eval _ _
    rw [switched_eval,eval_zero]
    exact X_pow_dvd_iff.mp (he z) _ hi
  rw [← switched_coeff,hz,coeff_zero]

theorem polarize_one (hb : b ≠ 0)
    (he : ∀ z : ℕ, X^k ∣ bracket l h
      (fun x => H x * (A x + C (z:K) * (C b * B x))^(n+1))) :
    X^k ∣ bracket l h (fun x => (B x * H x) * A x^n) := by
  let P (x : RTree) := C (H x) * (C (A x) + C (C b * B x) * Y)^(n+1)
  have hh (z : ℕ) : X^k ∣ (bracket l h P).eval (C (z:K)) := by
    change X^k ∣ evalRingHom (C (z:K)) (bracket l h P)
    rw [bracket_map]
    simpa only [P,coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_add,eval_X,
      mul_comm (C b * _) (C _)] using he z
  have ht := coefficient_dvd hh 1
  have hc (x : RTree) : (P x).coeff 1 =
      C (((n+1:ℕ):K)*b) * (B x * H x * A x^n) := by
    unfold P
    rw [coeff_C_mul,linear_coeff,map_mul,map_natCast]
    ring
  rw [bracket_coeff,show (fun x => (P x).coeff 1) = _ from funext hc,bracket_mul] at ht
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  have hz := X_pow_dvd_iff.mp ht _ hi
  rw [coeff_C_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hb)


variable {ι : Type} {S : Finset ι} {B : ι → RTree → K[X]} {b : ι → K}

/-- All independent increments are taken before truncating the cost
series. An arbitrary list of indices allows repeated mixed factors. -/
def Joint (l h : Multiset RTree) (k m : ℕ) (A : RTree → K[X]) (S : Finset ι)
    (B : ι → RTree → K[X]) : Prop :=
  ∀ (js : List ι), (∀ j ∈ js, j ∈ S) → ∀ n, js.length+n < m →
    X^k ∣ bracket l h (fun x => (js.map fun j => B j x).prod * A x ^ n)

def pencil (A : RTree → K[X]) (S : Finset ι) (b : ι → K)
    (B : ι → RTree → K[X]) (c : ι → ℕ) (x : RTree) :=
  A x + ∑ j ∈ S, C (c j : K) * (C (b j) * B j x)

omit [IsDomain K] [CharZero K] in
theorem pencil_step [DecidableEq ι] (A : RTree → K[X]) (b : ι → K)
    (B : ι → RTree → K[X]) (c : ι → ℕ) {i : ι} (hi : i ∈ S) (z : ℕ) (x : RTree) :
    pencil A S b B (fun j => c j + if i = j then z else 0) x =
    pencil A S b B c x + C (z:K) * (C (b i) * B i x) := by
  simp only [pencil,Nat.cast_add,map_add,add_mul,sum_add_distrib,← add_assoc]
  congr 1
  rw [sum_eq_single_of_mem i hi,ite_eq_left rfl]
  intro j _ hj
  rw [ite_eq_right hj.symm,Nat.cast_zero,map_zero,zero_mul]

theorem polarize (hb : ∀ j ∈ S, b j ≠ 0)
    (he : ∀ c : ι → ℕ, ∀ n < m,
      X^k ∣ bracket l h (fun x => pencil A S b B c x ^ n)) : Joint l h k m A S B := by
  classical
  have hh (js : List ι) (hs : ∀ j ∈ js, j ∈ S) (n : ℕ) (hn : js.length+n < m) (c : ι → ℕ) :
      X^k ∣ bracket l h
        (fun x => (js.map fun j => B j x).prod * pencil A S b B c x ^ n) := by
    induction js generalizing n c with
    | nil => simpa using he c n (by simpa using hn)
    | cons i js ih =>
      have hi := hs i (by simp)
      simp only [List.map_cons,List.prod_cons]
      apply polarize_one (hb i hi)
      intro z
      have hz := ih (fun j hj => hs _ (by simp [hj])) (n+1)
        (by rw [List.length_cons] at hn; omega) (fun j => c j + if i=j then z else 0)
      simpa only [pencil_step A b B c hi] using hz
  intro js hs n hn
  simpa [pencil] using hh js hs n hn (fun _ => 0)

omit [IsDomain K] [CharZero K] in
theorem Joint.base (hJ : Joint l h k m A S B) (hn : n < m) :
    X^k ∣ bracket l h (fun x => A x ^ n) := by
  simpa using hJ [] (by simp) n (by simpa using hn)


end StanleyM3.Disjoint
