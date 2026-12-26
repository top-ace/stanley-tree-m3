module
public import StanleyM3.Connected.Geometry
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Differentiate a polynomial in the cut labels, then evaluate the outside
root component at 1-z. Keeping the derivative before specialization counts
one marked component, including repeated components of equal order. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree
open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self)

def mark (j : ℕ) (F : R[X]) : ℚ[X] :=
  F.sum fun i a => geo (pderiv j a) * (1-X)^i

theorem mark_add (j : ℕ) (F G : R[X]) :
    mark j (F+G) = mark j F + mark j G := by
  exact sum_add_index _ _ _ (by simp) (by simp [add_mul])

theorem mark_monomial (j n : ℕ) (a : R) :
    mark j (monomial n a) = geo (pderiv j a) * (1-X)^n := by
  rw [mark,sum_monomial_index _ _ (by simp)]

theorem mark_C (j : ℕ) (a : R) : mark j (C a) = geo (pderiv j a) := by
  rw [mark,sum_C_index (by simp),pow_zero,mul_one]

theorem mark_X (j : ℕ) : mark j X = 0 := by
  rw [mark,sum_X_index (by simp),MvPolynomial.pderiv_one,map_zero,zero_mul]

theorem mark_one (j : ℕ) : mark j 1 = 0 := by
  rw [← map_one (C : R →+* R[X]),mark_C,MvPolynomial.pderiv_one,map_zero]

theorem mass_monomial (n : ℕ) (a : R) : mass (monomial n a) = geo a * (1-X)^n :=
  eval₂_monomial _ _

theorem mark_mul (j : ℕ) (F G : R[X]) :
    mark j (F*G) = mark j F * mass G + mass F * mark j G := by
  induction F using Polynomial.induction_on' with
  | add F F' h h' =>
    rw [add_mul,mark_add,h,h',mark_add,map_add]
    ring
  | monomial i a =>
    induction G using Polynomial.induction_on' with
    | add G G' h h' =>
      rw [mul_add,mark_add,h,h',mark_add,map_add]
      ring
    | monomial k b =>
      rw [monomial_mul_monomial,mark_monomial,pderiv_mul,map_add,map_mul,map_mul,pow_add,
        mark_monomial,mark_monomial,mass_monomial,mass_monomial]
      ring

/-- Contributions from a forest whose root-facing edges have been fixed. -/
def marks (j : ℕ) (s : Multiset RTree) := (s.map fun x => mark j x.D).sum

theorem marks_add (j : ℕ) (s t : Multiset RTree) :
    marks j (s+t) = marks j s + marks j t := by simp [marks]

theorem mark_product (j : ℕ) (s : Multiset RTree) :
    mark j (s.map D).prod = marks j s := by
  induction s using Multiset.induction_on with
  | empty => simp [marks,mark_one]
  | @cons x s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,mark_mul,mass_D,mass_product,
      one_mul,mul_one,ih]
    simp [marks]

/-- A marked component is either the root component or lies in one branch.
In the latter case the boundary contributes z. -/
theorem geo_derivative (x : RTree) (j : ℕ) :
    geo (pderiv (j+1) x.U) = (S x).coeff (j+1) + X * marks (j+1) x.children := by
  have hs : (S x).coeff (j+1) = geo ((outside x).coeff j) := by
    rw [S,coeff_map,show x.L = X * outside x from x.L_eq,coeff_X_mul]
  have hf : (∑ i ∈ Finset.range x.order,
      pderiv (j+1) (p (i+1)) * (outside x).coeff i) = (outside x).coeff j := by
    by_cases h : j < x.order
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr h)]
      · rw [p,pderiv_X_self,one_mul]
      · intro i _ hi
        rw [p,pderiv_X_of_ne (by omega),zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt ((outside_bound x).trans_le (not_lt.mp h))]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    rw [p,pderiv_X_of_ne (by omega),zero_mul]
  rw [U_outside,map_sum]
  simp only [pderiv_mul]
  rw [Finset.sum_add_distrib,hf,map_add,hs,← mark_product,← outside]
  congr 1
  rw [mark,sum_over_range' _ (by simp) _ (outside_bound x),map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,geo_p]
  ring

theorem mark_D (x : RTree) (j : ℕ) :
    mark (j+1) x.D = (S x).coeff (j+1) + marks (j+1) x.children := by
  rw [D_eq,mark_add,mark_C,geo_derivative,L_eq,mark_mul,mark_X,mass_X,mark_product]
  ring

/-- After attaching a branch, its root-containing sets gain one extra
boundary edge. This is the coefficient form of C + (z-1) S. -/
theorem contribution (x : RTree) (j : ℕ) :
    X * mark (j+1) x.D =
      geo (pderiv (j+1) x.U) + (X-1) * (S x).coeff (j+1) := by
  rw [mark_D,geo_derivative]
  ring

theorem marks_mul (j : ℕ) (s : Multiset RTree) :
    X * marks (j+1) s = geo (pderiv (j+1) (s.map U).sum) +
      (X-1) * (s.map fun x => (S x).coeff (j+1)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [marks]
  | @cons x s ih =>
    rw [show marks (j+1) (x ::ₘ s) = mark (j+1) x.D + marks (j+1) s by simp [marks],
      mul_add,contribution,ih,Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,
      Multiset.sum_cons,map_add (pderiv (j+1)),map_add geo]
    ring

end StanleyM3.Connected

