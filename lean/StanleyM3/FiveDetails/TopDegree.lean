module
public import StanleyM3.FiveDetails.RootFractions

/-! Scaling the two shifted marks together isolates the homogeneous part of highest degree. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}


def gradedFactor (a k : ℕ) (T Z : Series) (t : RTree) :=
  C (liftF (Cross.body a k t))+X*C (T+zTerm k Z t)
def gradedRows (a k : ℕ) (T Z : Series) (L : Fin m → RTree) (U : Fin m → Series) :=
  ∑ i,C (U i)*∏ t ∈ univ.erase i,gradedFactor a k T Z (L t)
def gradedDirection (a k j : ℕ) (x y : Fin m → RTree) (b z : Fin m) (T Z : Series) :=
  gradedRows a k T Z x (row a k j x y b z x)-gradedRows a k T Z y (row a k j x y b z y)

theorem eval_graded_rows (a k : ℕ) (T Z v : Series) (L : Fin m → RTree) (U : Fin m → Series) :
    (gradedRows a k T Z L U).eval v =
    (unidir (freeTerm a k (v*Z) ∘ L) U).eval (v*T) := by
  simp only [gradedRows,unidir_eval,gradedFactor,eval_finsetSum,eval_mul,eval_C,eval_prod,
    eval_add,eval_X,Function.comp_apply]
  apply sum_congr rfl
  intro i _
  apply congrArg (U i * ·)
  exact prod_congr rfl fun t _ => by rw [freeTerm,zTerm,zTerm];ring

theorem eval_graded_direction (a k j : ℕ) (x y : Fin m → RTree) (b z : Fin m) (T Z v : Series) :
    (gradedDirection a k j x y b z T Z).eval v=
    (directionPoly a k j x y b z (v*Z)).eval (v*T) := by
  rw [gradedDirection,directionPoly,eval_sub,eval_sub,eval_graded_rows,eval_graded_rows]

theorem graded_top (a k : ℕ) (T Z : Series) (L : Fin m → RTree) (U : Fin m → Series) :
    (gradedRows a k T Z L U).coeff (m-1)=
    ∑ i,U i*∏ t ∈ univ.erase i,(T+zTerm k Z (L t)) := by
  rw [gradedRows,finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  have h₀ : ∀ t ∈ univ.erase i,(gradedFactor a k T Z (L t)).natDegree≤1 := by
    intro t _
    exact natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))
  have he := Polynomial.coeff_prod_of_natDegree_le (univ.erase i)
    (fun t => gradedFactor a k T Z (L t)) 1 h₀
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,mul_one] at he
  rw [coeff_C_mul,he]
  simp [gradedFactor]

theorem Point.dertop (p : Point g x y q w j) (b z : Fin m) (T Z : Series) :
    (gradedDirection a k j x y b z T Z).coeff (m-1)=
    ∑ i,liftF (jump a j x y i)*∏ t ∈ univ.erase i,(T+zTerm k Z (x t)) := by
  rw [gradedDirection,coeff_sub,graded_top,graded_top,← sum_sub_distrib]
  simp only [zTerm,p.same,← sub_mul,row_delta]

end StanleyM3.FiveDetails
