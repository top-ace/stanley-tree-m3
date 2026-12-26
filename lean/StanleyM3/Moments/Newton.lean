module
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Ideal.Operations

/-! Newton identities with a multiplier, for use in nilpotent quotients.
The multiplier is kept on both sides, so no cancellation in the quotient
is required except by nonzero rational constants. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Finset MvPolynomial
open scoped Classical
variable {ι A : Type*} [Fintype ι] [CommRing A] {x y : ι → A} {k : ℕ}

def power (x : ι → A) (k : ℕ) : A := ∑ i, x i ^ k
def elem (x : ι → A) (k : ℕ) : A := (univ.val.map x).esymm k

@[simp] theorem power_zero (x : ι → A) : power x 0 = Fintype.card ι := by simp [power]
@[simp] theorem elem_zero (x : ι → A) : elem x 0 = 1 := Multiset.esymm_zero _

theorem elem_vanish (x : ι → A) (h : Fintype.card ι < k) : elem x k = 0 :=
  Multiset.esymm_of_card_lt (by simpa using h)

theorem eval_power (x : ι → A) (k : ℕ) : eval x (psum ι A k) = power x k := by
  simp only [psum,power,map_sum,map_pow,eval_X]

theorem eval_elem (x : ι → A) (k : ℕ) : eval x (esymm ι A k) = elem x k := by
  simp only [esymm,elem,esymm_map_val,map_sum,map_prod,eval_X]

theorem newton_elem (x : ι → A) (k : ℕ) :
    (k : A) * elem x k = (-1) ^ (k+1) *
      ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * elem x a.1 * power x a.2 := by
  simpa only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,eval_elem,eval_power]
    using congrArg (eval x) (mul_esymm_eq_sum ι A k)

theorem newton_power (x : ι → A) (hk : 0 < k) :
    power x k = (-1) ^ (k+1) * k * elem x k -
      ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k, (-1) ^ a.1 * elem x a.1 * power x a.2 := by
  simpa only [map_sub,map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,eval_elem,eval_power]
    using congrArg (eval x) (psum_eq_mul_esymm_sub_sum ι A k hk)

theorem power_mem {I : Ideal A} (h : ∀ i, x i ∈ I) (hk : 0 < k) :
    power x k ∈ I := by
  exact Submodule.sum_mem I (fun i _ => I.pow_mem_of_mem (h i) _ hk)

theorem elem_mem {I : Ideal A} (h : ∀ i, x i ∈ I) (hk : 0 < k) :
    elem x k ∈ I := by
  rw [elem,esymm_map_val]
  refine Submodule.sum_mem I fun s hs => ?_
  obtain ⟨i,hi⟩ := card_pos.mp (hk.trans_eq (mem_powersetCard.mp hs).2.symm)
  exact I.prod_mem hi (h i)

theorem symmetric_of_elem (h : ∀ k ≤ Fintype.card ι, elem x k = elem y k)
    {f : MvPolynomial ι A} (hf : f.IsSymmetric) : eval x f = eval y f := by
  obtain ⟨q,hq⟩ := esymmAlgHom_surjective A (le_refl (Fintype.card ι)) ⟨f,hf⟩
  have he : (⇑(eval x) ∘ fun i : Fin (Fintype.card ι) => esymm ι A (i.val+1)) =
      (⇑(eval y) ∘ fun i : Fin (Fintype.card ι) => esymm ι A (i.val+1)) := by
    funext i
    exact (eval_elem x _).trans ((h _ i.isLt).trans (eval_elem y _).symm)
  have hf' : ↑(esymmAlgHom ι A _ q) = f := congrArg Subtype.val hq
  rw [← hf',esymmAlgHom_apply,aeval_def,algebraMap_eq,← eval_assoc,← eval_assoc,he]

variable [Algebra ℚ A]

omit [Algebra ℚ A] in
theorem scaled_product {u u' v v' q : A} (hu : q * u = q * u')
    (hv : q * v = q * v') : q * (u * v) = q * (u' * v') := by
  rw [← mul_assoc,hu,mul_assoc,mul_left_comm,hv,mul_left_comm]

theorem nat_unit (A : Type*) [CommRing A] [Algebra ℚ A] {k : ℕ} (hk : 0 < k) :
    IsUnit (k : A) := by
  have h : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr h).map (algebraMap ℚ A)

theorem scaled_elem {q : A} (h : ∀ j ≤ k, q * power x j = q * power y j) :
    q * elem x k = q * elem y k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k.eq_zero_or_pos with rfl|hk
    · simp
    apply (nat_unit A hk).mul_right_inj.mp
    rw [mul_left_comm,newton_elem,mul_left_comm (k : A),newton_elem,
      mul_left_comm q,mul_left_comm q]
    apply congrArg (fun z => (-1 : A) ^ (k+1) * z)
    rw [Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ha,hlt⟩ := mem_filter.mp ha
    have he := mem_antidiagonal.mp ha
    refine scaled_product ?_ (h a.2 (by omega))
    rw [mul_left_comm,mul_left_comm q,ih a.1 hlt (fun j hj => h j (hj.trans hlt.le))]

theorem elem_of_power (h : ∀ j ≤ k, power x j = power y j) :
    elem x k = elem y k := by
  simpa using scaled_elem (q := 1) (x := x) (y := y) (k := k)
    (fun j hj => by rw [h j hj])

theorem symmetric_of_power (h : ∀ j ≤ Fintype.card ι, power x j = power y j)
    {f : MvPolynomial ι A} (hf : f.IsSymmetric) : eval x f = eval y f :=
  symmetric_of_elem (fun _ hk => elem_of_power fun j hj => h j (hj.trans hk)) hf

end StanleyM3.Moments
