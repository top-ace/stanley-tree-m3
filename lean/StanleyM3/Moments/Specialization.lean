module
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Tactic.Ring

/-! Rational specialization away from a finite set of poles and zeros.
A single nonzero polynomial cuts out all the excluded assignments. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Finset MvPolynomial
open scoped Classical
variable {σ K : Type} [Field K] [Algebra (MvPolynomial σ ℚ) K]
variable {x : σ → ℚ} {u v : K} {a b : ℚ}

local notation "ι₀" => algebraMap (MvPolynomial σ ℚ) K

/-- The rational function u is defined at x and takes the value a.
There is no total evaluation homomorphism out of a rational function field. -/
def Specializes (x : σ → ℚ) (u : K) (a : ℚ) : Prop :=
  ∃ f g : MvPolynomial σ ℚ, eval x g ≠ 0 ∧ u * ι₀ g = ι₀ f ∧ a * eval x g = eval x f

theorem specializes_zero (x : σ → ℚ) : Specializes x (0 : K) 0 := by
  exact ⟨0,1,by simp,by simp,by simp⟩

theorem specializes_one (x : σ → ℚ) : Specializes x (1 : K) 1 := by
  exact ⟨1,1,by simp,by simp,by simp⟩

theorem Specializes.sub (h : Specializes x u a) (h' : Specializes x v b) :
    Specializes x (u-v) (a-b) := by
  obtain ⟨f,g,hg,hu,ha⟩ := h
  obtain ⟨p,q,hq,hv,hb⟩ := h'
  refine ⟨f*q-p*g,g*q,by rw [map_mul]; exact mul_ne_zero hg hq,?_,?_⟩
  · rw [map_mul,map_sub,map_mul,map_mul,← hu,← hv]
    ring
  rw [map_mul,map_sub,map_mul,map_mul,← ha,← hb]
  ring

theorem Specializes.add (h : Specializes x u a) (h' : Specializes x v b) :
    Specializes x (u+v) (a+b) := by
  simpa using h.sub ((specializes_zero x).sub h')

theorem Specializes.mul (h : Specializes x u a) (h' : Specializes x v b) :
    Specializes x (u*v) (a*b) := by
  obtain ⟨f,g,hg,hu,ha⟩ := h
  obtain ⟨p,q,hq,hv,hb⟩ := h'
  refine ⟨f*p,g*q,by rw [map_mul]; exact mul_ne_zero hg hq,?_,?_⟩
  · rw [map_mul,map_mul,← hu,← hv]
    ring
  rw [map_mul,map_mul,← ha,← hb]
  ring

theorem Specializes.square (h : Specializes x u a) : Specializes x (u^2) (a^2) := by
  rw [sq,sq]
  exact h.mul h

theorem specializes_prod {ι : Type*} {s : Finset ι} {f : ι → K} {g : ι → ℚ}
    (h : ∀ i ∈ s, Specializes x (f i) (g i)) :
    Specializes x (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (specializes_one (K := K) x)
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable [IsFractionRing (MvPolynomial σ ℚ) K]

theorem Specializes.unique (h : Specializes x u a) (h' : Specializes x u b) : a = b := by
  have he := h.sub h'
  rw [sub_self] at he
  obtain ⟨f,g,hg,hu,ha⟩ := he
  rw [zero_mul,← map_zero ι₀,(IsFractionRing.injective _ _).eq_iff] at hu
  rw [← hu,map_zero] at ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hg)

theorem Specializes.inv (h : Specializes x u a) (ha : a ≠ 0) :
    Specializes x u⁻¹ a⁻¹ := by
  have hu : u ≠ 0 := by
    intro hz
    subst u
    exact ha (h.unique (specializes_zero x))
  obtain ⟨f,g,hg,he,hf⟩ := h
  refine ⟨g,f,by rw [← hf]; exact mul_ne_zero ha hg,?_,?_⟩
  · rw [← he,inv_mul_cancel_left₀ hu]
  rw [← hf,inv_mul_cancel_left₀ ha]

theorem generic_value (σ : Type) [Algebra (MvPolynomial σ ℚ) K]
    [IsFractionRing (MvPolynomial σ ℚ) K] (u : K) :
    ∃ f : MvPolynomial σ ℚ, f ≠ 0 ∧ ∀ x, eval x f ≠ 0 →
      ∃ a : ℚ, Specializes x u a ∧ (u ≠ 0 → a ≠ 0) := by
  by_cases hu : u = 0
  · subst u
    exact ⟨1,one_ne_zero,fun x _ => ⟨0,specializes_zero x,fun h => (h rfl).elim⟩⟩
  obtain ⟨p,q,hq,hp⟩ := IsFractionRing.div_surjective (MvPolynomial σ ℚ) u
  have hn := nonZeroDivisors.ne_zero hq
  have hp' : p ≠ 0 := by intro he; rw [he,map_zero,zero_div] at hp; exact hu hp.symm
  refine ⟨p*q,mul_ne_zero hp' hn,fun x hx => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hx
  refine ⟨eval x p / eval x q,⟨p,q,hx.2,?_,div_mul_cancel₀ _ hx.2⟩,
    fun _ => div_ne_zero hx.1 hx.2⟩
  exact (eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq)).mp hp.symm

theorem generic_family (σ : Type) [Algebra (MvPolynomial σ ℚ) K]
    [IsFractionRing (MvPolynomial σ ℚ) K] {ι : Type*} [Fintype ι] (f : ι → K) :
    ∃ g : MvPolynomial σ ℚ, g ≠ 0 ∧ ∀ x, eval x g ≠ 0 →
      ∀ i, ∃ a : ℚ, Specializes x (f i) a ∧ (f i ≠ 0 → a ≠ 0) := by
  choose g hg hh using fun i => generic_value σ (f i)
  refine ⟨∏ i, g i,prod_ne_zero_iff.mpr (fun i _ => hg i),fun x hx i => ?_⟩
  rw [map_prod,prod_ne_zero_iff] at hx
  exact hh i x (hx i (mem_univ i))

theorem avoid_zeros {f g : MvPolynomial σ ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ x, eval x f ≠ 0 ∧ eval x g ≠ 0 := by
  by_contra! h
  apply mul_ne_zero hf hg
  apply MvPolynomial.funext
  intro x
  rw [map_mul,map_zero,mul_eq_zero]
  exact or_iff_not_imp_left.mpr (h x)

end StanleyM3.Moments
