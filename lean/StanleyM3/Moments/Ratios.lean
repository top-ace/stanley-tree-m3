module
public import StanleyM3.Moments.Array

/-! The two perturbed root lists live in K[T]. Equality of all their
intermediate coefficients yields the cubic moments of the weights. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Finset Polynomial
variable {K : Type*} [Field K] {m : ℕ} {b v w : Fin m → K}

def plusList (b : Fin m → K) (i : Fin m) : K[X] := C (alpha b i) * X + C (b i)
def minusList (b : Fin m → K) (i : Fin m) : K[X] := C (-alpha b i) * X + C (b i)

theorem plusList_injective (hb : Function.Injective b) : Function.Injective (plusList b) := by
  intro i j hij
  apply hb
  simpa [plusList] using congrArg (eval 0) hij

theorem perturbed_diff (hb : Function.Injective b) {i j : Fin m} (hne : j ≠ i) :
    plusList b i - minusList b j = C (b i - b j) * (1 - C (slope b i j) * X) := by
  have he : (b i - b j) * slope b i j = -(alpha b i + alpha b j) := by
    rw [slope,← neg_sub (b j) (b i),neg_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr (hb.ne hne))]
  rw [mul_sub,mul_one,← mul_assoc,← map_mul,he,map_neg,map_add,map_sub,
    plusList,minusList,map_neg]
  ring

theorem perturbed_product (hb : Function.Injective b) (i : Fin m) :
    (rootsPoly (minusList b)).eval (plusList b i) =
      2 * X * ((offRow (slope b) i).map (fun u => 1 - C u * X)).prod := by
  rw [eval_rootsPoly,← Finset.mul_prod_erase _ _ (mem_univ i)]
  have he : plusList b i - minusList b i = 2 * X * C (alpha b i) := by
    rw [plusList,minusList,map_neg]
    ring
  rw [he,prod_congr rfl (fun j hj => perturbed_diff hb (mem_erase.mp hj).1),
    prod_mul_distrib,← map_prod,← mul_assoc,mul_assoc (2 * X),← map_mul,alpha_cancel hb,
    map_one,mul_one,offRow,Multiset.map_map]
  rfl

theorem perturbed_constant (hm : 0 < m) (hb : Function.Injective b)
    {s : Multiset K} (hs : ∀ i, offRow (slope b) i = s) :
    ∃ a : K[X], rootsPoly (minusList b) - rootsPoly (plusList b) = C a := by
  refine ⟨2 * X * (s.map fun u => 1 - C u * X).prod,?_⟩
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (plusList_injective hb)
  · intro i
    rw [eval_sub,rootsPoly_at,sub_zero,eval_C,perturbed_product hb,hs]
  rw [Fintype.card_fin,natDegree_C,max_lt_iff]
  exact ⟨rootsPoly_sub_degree hm _ _,hm⟩

theorem coeff_affine_pow (a b : K) {k n : ℕ} (hk : k ≤ n) :
    ((C a * X + C b)^n).coeff k = a^k * b^(n-k) * (n.choose k : K) := by
  have he (j : ℕ) :
      (C a * X)^j * C b^(n-j) * (n.choose j : K[X]) =
        C (a^j * b^(n-j) * (n.choose j : K)) * X^j := by
    rw [map_mul,map_mul,map_pow,map_pow,C_eq_natCast,mul_pow]
    ring
  rw [add_pow,finsetSum_coeff]
  simp_rw [he,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega)),ite_eq_left rfl]
  exact fun j _ hj => ite_eq_right (Ne.symm hj)

variable [CharZero K]

theorem cubic_moments (hb : Function.Injective b)
    {s : Multiset K} (hs : ∀ i, offRow (slope b) i = s)
    {n : ℕ} (hn : n+3 < m) : ∑ i, alpha b i * (alpha b i)^2 * b i^n = 0 := by
  obtain ⟨a,ha⟩ := perturbed_constant (by omega) hb hs
  have he := congrArg (fun P : K[X] => P.coeff 3) (powers_of_constant ha hn)
  have h₃ : 3 ≤ n+3 := by omega
  simp only [power,finsetSum_coeff,minusList,plusList,coeff_affine_pow _ _ h₃,
    Nat.add_sub_cancel,← sum_mul] at he
  have hc : ((n+3).choose 3 : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos h₃).ne'
  have hh := mul_right_cancel₀ hc he
  have hd (i : Fin m) : (-alpha b i)^3 * b i^n = -(alpha b i ^ 3 * b i^n) := by ring
  simp_rw [hd,Finset.sum_neg_distrib] at hh
  have hz : ∑ i, alpha b i ^ 3 * b i ^ n = 0 := by
    linear_combination -hh / 2
  exact Eq.trans (sum_congr rfl fun i _ => by ring) hz

/-- Divided differences, second assertion and quadratic consequence.
The first assertion is `divided_affine`. -/
theorem ratios (hb : Function.Injective b) (h : balanced (entry b v w)) :
    ∃ A β γ : K, (∀ i, v i = A + β * b i + γ * alpha b i ∧
      w i = A + β * b i - γ * alpha b i) ∧
      (γ ≠ 0 → ∃ q : K[X], q.natDegree ≤ 2 ∧ ∀ i, q.eval (b i) = (alpha b i)^2) := by
  obtain ⟨A,β,γ,he⟩ := matching_forms hb h
  refine ⟨A,β,γ,he,fun hg => ?_⟩
  obtain ⟨s,hs⟩ := slopes_identical hb h he hg
  exact poly_of_low_moments hb (v := fun i => (alpha b i)^2)
    (fun n hn => cubic_moments hb hs hn)

end StanleyM3.Moments
