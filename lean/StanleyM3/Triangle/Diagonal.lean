module
public import StanleyM3.Triangle.PathLift

@[expose] public section
noncomputable section
namespace StanleyM3.Triangle
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint
open MvPolynomial (pderiv)
open scoped Classical
variable {a m s c k i j n r e g b z : ℕ} {l h u v T : Multiset RTree} {x y : RTree}

/-- Repeated marks are ordinary coefficients. The mixed derivative
counts each repeated pair twice. -/
def factor (r j : ℕ) : ℚ[X] := if r=j then C (1/2:ℚ) else 1

def ordinaryD (r j : ℕ) (x : RTree) : Series :=
  C (factor r j) * Disjoint.mix r j x

theorem factor_self (r : ℕ) : factor r r + factor r r = 1 := by
  rw [factor,ite_eq_left rfl,← map_add]
  norm_num

theorem ordinary_repeat (r : ℕ) (x : RTree) :
    2 * ordinaryD r r x=Disjoint.mix r r x := by
  rw [two_mul,ordinaryD,← add_mul,← map_add,factor_self,map_one,one_mul]

theorem ordinary_distinct (h : r≠j) (x : RTree) :
    ordinaryD r j x=Disjoint.mix r j x := by
  rw [ordinaryD,factor,ite_eq_right h,map_one,one_mul]

theorem ordinary_bound (hx : x.order=a) (r j : ℕ) :
    (ordinaryD r j x).natDegree ≤ a-(r+j) :=
  (natDegree_C_mul_le ..).trans (mix_bound hx r j)

theorem mix_last (hx : x.order = a) (hr : 0<r) (hj : 0<j)
    (ha : n+r+j = a) :
    (Disjoint.mix r j x).coeff n =
      (deriv j x).coeff n + ((deriv r x).coeff n +
        X * ∑ l ∈ range n, (Disjoint.mix r j x).coeff l) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have h₀ : pderiv j (pderiv r x.P)=0 := by
      apply Connected.pderiv_of_degree
      exact (pd_bound (le_refl _) r).trans_lt (by have := x.P_degree;omega)
    rw [Disjoint.mix,double_host x hr hj (by omega),hx,show a-(r+j)=0 by omega,
      h₀,map_add,map_zero geom,zero_add,map_add,map_add,geom_layer,geom_layer,geo_complete,
      coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
      ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl,Three.lower_deriv hx hj (by omega),
      Three.lower_deriv hx hr (by omega)]
    simp
  exact Three.mix_top hx hr hj hn ha


theorem diagonal (hs : ∀ x∈T,x.order=a) (hr : 0<r) (hj : r≤j) (ha : n+r+j=a)
    (he : r<j → Common T (fun x => (deriv j x).coeff n))
    (hm : Through T r n (Disjoint.mix r j)) :
    Generated T r n (fun x => (ordinaryD r j x).coeff n-(deriv r x).coeff n) := by
  have ht : Generated T r n (fun x => X*∑ l∈range n,(Disjoint.mix r j x).coeff l) :=
    (Generated.sum (range n) (fun l hl => hm _ (mem_range.mp hl))).scale X
  rcases hj.eq_or_lt with rfl|hj
  · apply (ht.scale (factor r r)).eq
    intro x hx
    rw [ordinaryD,coeff_C_mul,mix_last (hs x hx) hr hr ha]
    linear_combination (deriv r x).coeff n * factor_self r
  apply ((Generated.common (he hj)).add ht).eq
  intro x hx
  rw [ordinary_distinct hj.ne,mix_last (hs x hx) hr (by omega) ha]
  ring

end StanleyM3.Triangle
