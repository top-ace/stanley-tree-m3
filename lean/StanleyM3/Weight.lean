module
public import StanleyM3.RootedTree
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Tactic.Ring

/-! Weight layers and completion, as in equations (attach) and (DX).
The coefficient ring is rational. Index zero is an unused indeterminate. -/
@[expose] public section
noncomputable section
namespace StanleyM3
open Polynomial

abbrev R := MvPolynomial ℕ ℚ
abbrev p (i : ℕ) : R := MvPolynomial.X i

def wt : R →ₐ[ℚ] R[X] := MvPolynomial.aeval fun i => C (p i) * X ^ i
def layer (a : R) (i : ℕ) := (wt a).coeff i
def Pure (n : ℕ) (a : R) : Prop := wt a = C a * X ^ n
def Below (n : ℕ) (a : R) : Prop :=
  ∀ φ : R →ₐ[ℚ] R, (∀ i < n, φ (p i) = p i) → φ a = a

@[simp] theorem wt_p (i : ℕ) : wt (p i) = C (p i) * X ^ i := MvPolynomial.aeval_X _ _

theorem wt_one (a : R) : (wt a).eval 1 = a := by
  induction a using MvPolynomial.induction_on with
  | C x => simp [wt, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add _ _ h k => simp [h, k]
  | mul_X _ n h => simp [show wt (MvPolynomial.X n) = _ from wt_p n, h, p]

theorem layer_mul_p (a : R) (n i : ℕ) :
    layer (a * p n) i = if n ≤ i then layer a (i - n) * p n else 0 := by
  simp only [layer, map_mul, wt_p, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C]

theorem layer_pure (a : R) (i : ℕ) : Pure i (layer a i) := by
  induction a using MvPolynomial.induction_on generalizing i with
  | C x =>
    cases i <;> simp [Pure, layer, wt, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add a b ha hb =>
    unfold Pure at *
    rw [show layer (a + b) i = layer a i + layer b i by simp [layer],
      map_add, ha, hb, map_add, add_mul]
  | mul_X a n ha =>
    rw [layer_mul_p]
    split
    · rename_i h
      unfold Pure at *
      rw [map_mul, ha, wt_p, map_mul, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel h]
    · simp [Pure]

theorem layer_below (a : R) {i n : ℕ} (h : i < n) : Below n (layer a i) := by
  intro φ hφ
  induction a using MvPolynomial.induction_on generalizing i with
  | C x =>
    cases i <;> simp [layer, wt, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add a b ha hb =>
    rw [show layer (a + b) i = layer a i + layer b i by simp [layer], map_add, ha h, hb h]
  | mul_X a j ha =>
    rw [layer_mul_p]
    split
    · rw [map_mul, ha (by omega), hφ j (by omega)]
    · exact map_zero φ

theorem expand {a : R} {n : ℕ} (h : (wt a).natDegree < n) :
    a = ∑ i ∈ Finset.range n, layer a i := by
  have he := congrArg (eval (1 : R)) ((wt a).as_sum_range_C_mul_X_pow' h)
  simpa only [wt_one, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    one_pow, mul_one, layer] using he

theorem below_of_degree {a : R} {n : ℕ} (h : (wt a).natDegree < n) : Below n a := by
  intro φ hφ
  conv_lhs => rw [expand h, map_sum]
  conv_rhs => rw [expand h]
  exact Finset.sum_congr rfl fun i hi => layer_below a (Finset.mem_range.mp hi) φ hφ

def complete (n : ℕ) (a : R) : R :=
  ∑ i ∈ Finset.range n, p (n-i) * layer a i

theorem complete_pure (n : ℕ) (a : R) : Pure n (complete n a) := by
  unfold Pure complete
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, wt_p, layer_pure a i, map_mul, mul_mul_mul_comm, ← pow_add,
    Nat.sub_add_cancel (Finset.mem_range.mp hi).le]

def subst (n : ℕ) (b : R) : R →ₐ[ℚ] R :=
  MvPolynomial.aeval fun i => if i = n then b else p i

@[simp] theorem subst_at (n : ℕ) (b : R) : subst n b (p n) = b := by simp [subst, p]
theorem subst_ne {i n : ℕ} (b : R) (h : i ≠ n) : subst n b (p i) = p i := by
  simp [subst, p, h]

theorem Below.subst_eq {n : ℕ} {a : R} (ha : Below n a) (b : R) : subst n b a = a :=
  ha _ fun _ h => subst_ne _ h.ne

theorem shift_inverse {n : ℕ} {a b : R} (_ha : Below n a) (hb : Below n b) (hab : b+a=0) :
    (subst n (p n + a)).comp (subst n (p n + b)) = AlgHom.id ℚ R := by
  apply MvPolynomial.algHom_ext
  intro i
  change subst n _ (subst n _ (p i)) = p i
  by_cases hi : i = n
  · subst i
    rw [subst_at, map_add, subst_at, hb.subst_eq, add_assoc, add_comm a b, hab, add_zero]
  · rw [subst_ne _ hi, subst_ne _ hi]

theorem prime_linear {n : ℕ} {a : R} (h : Below n a) : Prime (p n + a) := by
  have hm : Below n (-a) := fun φ hφ => by rw [map_neg, h φ hφ]
  let e := AlgEquiv.ofAlgHom _ _ (shift_inverse h hm (neg_add_cancel _))
    (shift_inverse hm h (add_neg_cancel _))
  have he : e (p n) = p n + a := subst_at _ _
  rw [← he, MulEquiv.prime_iff e]
  exact MvPolynomial.prime_X

end StanleyM3
