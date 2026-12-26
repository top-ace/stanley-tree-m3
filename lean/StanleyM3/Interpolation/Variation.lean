module
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {R S : Type*} [CommRing R] [CommRing S]
variable {x d b₀ : Fin m → R} {P Q H : R[X]}

/-- Node polynomial in the coordinate Y=-X of §6. -/
def nodes (x : Fin m → R) : R[X] := ∏ i, (X-C (x i))

def except (x : Fin m → R) (i : Fin m) : R[X] :=
  ∏ j ∈ univ.erase i, (X-C (x j))

def skipTwo (x : Fin m → R) (i j : Fin m) : R[X] :=
  ∏ k ∈ (univ.erase i).erase j, (X-C (x k))

def row (x d : Fin m → R) : R[X] :=
  ∑ i, C (d i) * except x i

/-- First variation under x ↦ x + ε b, with d held fixed. -/
def variation (x d b : Fin m → R) : R[X] :=
  -∑ i, C (d i) * ∑ j ∈ univ.erase i, C (b j) * skipTwo x i j

theorem nodes_monic (x : Fin m → R) : (nodes x).Monic :=
  monic_prod_X_sub_C _ _

theorem nodes_split (x : Fin m → R) (i : Fin m) :
    nodes x = (X-C (x i))*except x i :=
  (mul_prod_erase _ _ (mem_univ i)).symm

theorem except_split (x : Fin m → R) (h : j ∈ univ.erase i) :
    except x i = (X-C (x j))*skipTwo x i j :=
  (mul_prod_erase _ _ h).symm

theorem deriv_except (x : Fin m → R) (i : Fin m) :
    derivative (except x i) = ∑ j ∈ univ.erase i,skipTwo x i j := by
  simp only [except,derivative_prod_finset,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,skipTwo]

def motion (x d b : Fin m → R) : R[X][X] :=
  ∑ i, C (C (d i))*∏ j ∈ univ.erase i,(C (X-C (x j))-X*C (C (b j)))

theorem variation_eq (x d b : Fin m → R) :
    (derivative (motion x d b)).eval 0 = variation x d b := by
  simp only [motion,map_sum,zero_add,derivative_prod_finset,
    derivative_sub,derivative_C,derivative_mul,derivative_X,one_mul,mul_zero,
    add_zero,zero_sub,eval_finsetSum,eval_mul,eval_C,eval_prod,
    eval_sub,eval_X,zero_mul,sub_zero,eval_neg,mul_neg,sum_neg_distrib,variation]
  simp only [skipTwo,mul_comm (C (b _))]

theorem nodes_degree [Nontrivial R] (x : Fin m → R) : (nodes x).natDegree = m := by
  rw [nodes,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp


theorem variation_lt [Nontrivial R] (x d b : Fin m → R) (hm : 0<m) :
    (variation x d b).natDegree < m := by
  rw [variation,natDegree_neg]
  have hs : (∑ i, C (d i) * ∑ j ∈ univ.erase i, C (b j)*skipTwo x i j).natDegree ≤ m-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le ..).trans (natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (natDegree_C_mul_le ..).trans ?_)
    rw [skipTwo,natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
    simpa only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] using
      card_le_card (erase_subset j (univ.erase i))
  omega

end StanleyM3.Interpolation
