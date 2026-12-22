module
public import StanleyM3.HFT.NoQuad
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

theorem half_order (h : WithChild j x Z V) (hx : x.order = 2*j) : V.order = j := by
  have := upper_order h; omega

theorem half_core (h : WithChild j x Z V) (hx : x.order = 2*j) :
    x.L = High.core j x + C (p j) * V.L := by
  have hv := half_order h hx
  have e : x.L = V.L * Z.D := by
    rw [L_eq,h.2,Multiset.map_cons,Multiset.prod_cons,L_eq]; ring
  unfold High.core
  rw [e,Polynomial.map_mul,cut_core (fun _ ha => Nat.le_sub_one_of_lt ((child_lt ha).trans_eq hv)),
    show Z.D.map (cut (j-1)).toRingHom = High.A j Z from rfl,remove_top h.1]
  ring

/-- After removing the bisecting edge's contribution, each occurrence
of a j-component is counted once. -/
def scalar (j : ℕ) (x V : RTree) :=
  cut (j-1) (theta j x) + ∑ i ∈ Finset.Ico 1 j, p i * V.L.coeff i

theorem scalar_low (x : RTree) (hv : V.order = j) :
    cut (j-1) (scalar j x V) = scalar j x V := by
  rw [scalar,map_add,cut_nested le_rfl,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
  rw [map_mul,cut_p ha (by omega),cut_coeff (show Short (j-1) V from
    fun _ hy => Nat.le_sub_one_of_lt ((child_lt hy).trans_eq hv))]

theorem bisect (h : WithChild j x Z V) (hx : x.order = 2*j) (hs : Short j x) :
    x.D = High.A j x + C (p j) * (V.L + C (scalar j x V)) +
      C (translated (2*j) j x + p j ^ 2) := by
  have hv := half_order h hx
  have hj := hv ▸ V.order_pos
  have ht : theta j x = cut (j-1) (theta j x) + p j := by
    have he := congrArg (fun f : R[X] => f.coeff j) (half_core h hx)
    rw [coeff_add,High.core,coeff_map,coeff_C_mul,
      show V.L.coeff j = 1 by rw [← hv,← RTree.L_degree,V.L_monic.coeff_natDegree],mul_one] at he
    exact he
  rw [splitD hs (by omega) hj (half_core h hx),hx,ht,scalar]
  simp only [map_add,map_pow]
  ring

def slope (π : R →+* E) (j : ℕ) (x V : RTree) :=
  V.L.map (coord π (j-1)) + C (coord π (j-1) (scalar j x V))

theorem slope_map (π : R →+* E) (x : RTree) (hv : V.order = j) :
    (slope π j x V).map (algebraMap (lower π (j-1)) E) = S π V (π (scalar j x V)) := by
  rw [slope,Polynomial.map_add,Polynomial.map_C,coord_apply,scalar_low x hv,
    core_coord π (show Short (j-1) V from fun _ hy =>
      Nat.le_sub_one_of_lt ((child_lt hy).trans_eq hv))]
  rfl

theorem bisect_curve (π : R →+* E) (h : WithChild j x Z V)
    (hx : x.order = 2*j) (hs : Short j x) :
    curve (partA π j x) (slope π j x V) (π (p j))
      (π (translated (2*j) j x) + π (p j)^2) = x.D.map π := by
  rw [curve,partA,coord_back π (low_A j x),slope_map π x (half_order h hx),bisect h hx hs]
  simp only [S,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,map_add,map_pow]

theorem bisect_shape (π : R →+* E) (h : WithChild j x Z V) (hx : x.order = 2*j) :
    Shape (partA π j x) (slope π j x V) j j := by
  have hv := half_order h hx
  have hj : 0 < j := hv ▸ V.order_pos
  have hd : (C (coord π (j-1) (scalar j x V))).natDegree <
      (V.L.map (coord π (j-1))).natDegree := by rw [natDegree_C,V.L_monic.natDegree_map,RTree.L_degree,hv]; exact hj
  exact ⟨hj,hj,(monic_A j x).map _,(V.L_monic.map _).add_of_left (degree_lt_degree hd),
    by rw [partA,(monic_A j x).natDegree_map,deg_A,hx,two_mul],
    by rw [slope,natDegree_add_eq_left_of_natDegree_lt hd,V.L_monic.natDegree_map,RTree.L_degree,hv]⟩
end StanleyM3.HFT.Half
