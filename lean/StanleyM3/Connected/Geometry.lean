module
public import StanleyM3.HFT.Bar

/-! The size variable is the outer variable of ℚ[X][X], the boundary variable
is the inner one. Evaluation at y = 1-z normalizes an entire attached branch
to one. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree
open HFT.High HFT.Unused

/-- Specialize every positive index j to z(1-z)^(j-1). -/
def geo : R →+* ℚ[X] := MvPolynomial.eval₂Hom C fun j => X * (1-X)^(j-1)

@[simp] theorem geo_p (i : ℕ) : geo (p (i+1)) = X * (1-X)^i := by
  simp [geo,p]

def mass : R[X] →+* ℚ[X] := eval₂RingHom geo (1-X)

theorem mass_X : mass X = 1-X := eval₂_X _ _
theorem mass_C (a : R) : mass (C a) = geo a := eval₂_C _ _

/-- The reflected omitted polynomial with the factor for the root removed. -/
def outside (x : RTree) := (x.children.map D).prod

theorem outside_bound (x : RTree) : (outside x).natDegree < x.order := by
  have e : x.L = X * outside x := x.L_eq
  have h : outside x ≠ 0 := by
    intro h
    exact x.L_monic.ne_zero (by rw [e,h,mul_zero])
  have d := x.L_degree
  rw [e,natDegree_X_mul h] at d
  omega

theorem U_outside (x : RTree) :
    x.U = ∑ i ∈ Finset.range x.order, p (i+1) * (outside x).coeff i := by
  rw [completion_sum x le_rfl,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm 1,show x.L = X * outside x from x.L_eq,coeff_X_mul]

theorem geo_completion (x : RTree) : geo x.U = X * mass (outside x) := by
  rw [U_outside,map_sum]
  change _ = X * eval₂ geo (1-X) (outside x)
  rw [eval₂_eq_sum_range' _ (outside_bound x),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,geo_p]
  ring

theorem mass_D (x : RTree) : mass x.D = 1 := by
  induction x using RTree.induction with
  | h s ih =>
    have h : mass (outside (node s)) = 1 := by
      rw [outside,children_node,map_multiset_prod,Multiset.map_map]
      have hm : s.map (mass ∘ D) = s.map (fun _ => (1 : ℚ[X])) :=
        Multiset.map_congr rfl ih
      rw [hm]
      simp
    rw [D_eq,map_add,mass_C,geo_completion,show (node s).L = X * outside (node s)
      from (node s).L_eq,map_mul,mass_X,h]
    ring

theorem mass_product (s : Multiset RTree) : mass (s.map D).prod = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih => rw [Multiset.map_cons,Multiset.prod_cons,map_mul,mass_D,ih,one_mul]

theorem geo_U (x : RTree) : geo x.U = X := by
  rw [geo_completion,outside,mass_product,mul_one]

/-- The connected-set polynomial for sets containing the root. -/
def S (x : RTree) := x.L.map geo

/-- An attached branch either contributes a cut boundary edge or a set
containing its own root. -/
def branch (x : RTree) := C X + S x

def branchProduct (s : Multiset RTree) := (s.map branch).prod

theorem branch_eq (x : RTree) : branch x = x.D.map geo := by
  rw [D_eq,Polynomial.map_add,Polynomial.map_C,geo_U,add_comm]
  rfl

theorem branchProduct_eq (s : Multiset RTree) :
    branchProduct s = (s.map D).prod.map geo := by
  rw [branchProduct,Polynomial.map_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => branch_eq x)

theorem S_eq (x : RTree) : S x = X * branchProduct x.children := by
  rw [S,L_eq,Polynomial.map_mul,Polynomial.map_X,branchProduct_eq]

theorem S_node (s : Multiset RTree) : S (node s) = X * branchProduct s := by
  rw [S_eq,children_node]

theorem S_zero (x : RTree) : (S x).coeff 0 = 0 := by simp [S_eq]

theorem S_coeff (x : RTree) {i : ℕ} (hi : i ≤ x.order) :
    (S x).coeff i = geo (layer x.P (x.order-i)) := by
  rw [S,coeff_map,core_coeff rfl hi]

theorem S_degree (x : RTree) : (S x).natDegree = x.order :=
  ((x.L_monic.natDegree_map _).trans x.L_degree)

theorem branch_monic (x : RTree) : (branch x).Monic := by
  rw [branch_eq]; exact x.D_monic.map _

theorem branch_degree (x : RTree) : (branch x).natDegree = x.order := by
  rw [branch_eq,x.D_monic.natDegree_map,D_degree]

theorem branch_zero (x : RTree) : (branch x).coeff 0 = X := by
  rw [branch,coeff_add,S_zero,coeff_C_zero,add_zero]

theorem branchProduct_degree (s : Multiset RTree) :
    (branchProduct s).natDegree = total s := by
  induction s using Multiset.induction_on with
  | empty => simp [branchProduct]
  | @cons x s ih =>
    have h : branchProduct s ≠ 0 :=
      (monic_multiset_prod_of_monic s branch fun y _ => branch_monic y).ne_zero
    rw [show branchProduct (x ::ₘ s) = branch x * branchProduct s by
      simp [branchProduct],natDegree_mul (branch_monic x).ne_zero h,
      branch_degree,ih,total_cons]

theorem branchProduct_mass (s : Multiset RTree) :
    (branchProduct s).eval (1-X) = 1 := by
  rw [branchProduct_eq,eval_map]
  exact mass_product s

end StanleyM3.Connected

