module
public import StanleyM3.Weight
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Vandermonde

/-! ## Separation by the finite specializations of power sums

Repeat each of several rational colours a prescribed natural number of
times. A polynomial identity for all palettes therefore holds on a grid
of natural multiplicities. By polynomial interpolation it holds for
rational multiplicities as well. A Vandermonde matrix now gives arbitrary
values to every finite initial segment of the power sums, including p₀. -/
@[expose] public section
noncomputable section
namespace StanleyM3.NW
open Finset MvPolynomial
open scoped Classical
variable {n : ℕ} {F H : R}

/-- Substitute the power sums in a palette of size `k`. -/
def powerSums (k : ℕ) : R →ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
  aeval fun j => ∑ i : Fin k, X i ^ j

@[simp] theorem powerSums_p (k j : ℕ) :
    powerSums k (p j) = ∑ i : Fin k, X i ^ j := aeval_X _ _

theorem eval_powerSums (x : Fin n → ℚ) (F : R) :
    eval x (powerSums n F) = eval (fun j => ∑ i : Fin n, x i ^ j) F := by
  rw [powerSums,aeval_def,algebraMap_eq,← eval_assoc]
  simp only [Function.comp_def,map_sum,map_pow,eval_X]

/-- The weights here will first be multiplicities of colours. -/
def moments (x w : Fin n → ℚ) (j : ℕ) : ℚ := ∑ i, w i * x i ^ j

theorem moments_nat (x : Fin n → ℚ) (m : Fin n → ℕ) :
    ∃ (k : ℕ) (a : Fin k → ℚ),
      (fun j => ∑ i, a i ^ j) = moments x (fun i => (m i : ℚ)) := by
  let A := Σ i : Fin n, Fin (m i)
  let e := Fintype.equivFin A
  refine ⟨_,fun i => x (e.symm i).1,?_⟩
  funext j
  change (∑ i, x (e.symm i).1 ^ j) = _
  rw [← Equiv.sum_comp e (fun i => x (e.symm i).1 ^ j)]
  simp [A,Fintype.sum_sigma,moments]

def weightedSums (x : Fin n → ℚ) : R →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  aeval fun j => ∑ i, X i * C (x i ^ j)

theorem eval_weightedSums (x w : Fin n → ℚ) (F : R) :
    eval w (weightedSums x F) = eval (moments x w) F := by
  rw [weightedSums,aeval_def,algebraMap_eq,← eval_assoc]
  simp only [Function.comp_def,map_sum,map_mul,eval_X,eval_C]
  rfl

/-- Interpolate the multiplicities independently on the infinite grid ℕⁿ. -/
theorem eval_moments_eq (h : ∀ k, powerSums k F = powerSums k H)
    (x w : Fin n → ℚ) : eval (moments x w) F = eval (moments x w) H := by
  suffices weightedSums x F = weightedSums x H by
    rw [← eval_weightedSums,← eval_weightedSums,this]
  apply funext_set (fun _ => Set.range (Nat.cast : ℕ → ℚ))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro v hv
  choose m hm using fun i => hv i (Set.mem_univ _)
  obtain ⟨k,a,ha⟩ := moments_nat x m
  have he : (fun i => (m i : ℚ)) = v := _root_.funext hm
  rw [he] at ha
  rw [eval_weightedSums,eval_weightedSums,← ha,← eval_powerSums,← eval_powerSums,h]

theorem moments_cover (n : ℕ) (y : ℕ → ℚ) :
    ∃ x w : Fin n → ℚ, ∀ j < n, moments x w j = y j := by
  let x : Fin n → ℚ := fun i => i.val
  have hx : Function.Injective x :=
    Nat.cast_injective.comp Fin.val_injective
  have hu : IsUnit (Matrix.vandermonde x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
  obtain ⟨w,hw⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu (fun i => y i.val)
  exact ⟨x,w,fun j hj => congrFun hw ⟨j,hj⟩⟩

theorem eval_eq_on_vars {a b : ℕ → ℚ} (F : R)
    (h : ∀ j ∈ F.vars, a j = b j) : eval a F = eval b F :=
  eval₂Hom_congr' rfl (fun j hj _ => h j hj) rfl

/-- Joint injectivity requires no homogeneity assumption and also detects
the auxiliary variable p₀, which specializes to the palette size. -/
theorem powerSums_injective (h : ∀ k, powerSums k F = powerSums k H) : F = H := by
  apply MvPolynomial.funext
  intro y
  let s := F.vars ∪ H.vars
  obtain ⟨x,w,hx⟩ := moments_cover (s.sup id + 1) y
  have he (j : ℕ) (hj : j ∈ s) : moments x w j = y j :=
    hx j (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  exact (eval_eq_on_vars F (fun j hj => he j (mem_union_left _ hj))).symm.trans
    ((eval_moments_eq h x w).trans
      (eval_eq_on_vars H (fun j hj => he j (mem_union_right _ hj))))

end StanleyM3.NW
