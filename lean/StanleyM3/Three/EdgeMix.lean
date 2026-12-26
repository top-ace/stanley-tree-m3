module
public import StanleyM3.Three.MixedMarks

/-! At the top weight of a double marking its two possible host
terms are read from the corresponding single markings. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
open MvPolynomial (pderiv)

theorem lower_deriv (hx : x.order = a) (hr : 0 < r) (hn : n+r < a) :
    (geom (pderiv r x.P)).coeff n = (deriv r x).coeff n := by
  have he := Connected.pderiv_Q_below x (i := n) (j := a-r) (by omega) (by omega)
  rw [hx,Nat.sub_sub_self (by omega : r ≤ a)] at he
  rw [deriv,geom_coeff,geom_coeff,he]

theorem mix_prefix (hx : x.order = a) (hr : 0 < r) (hi : 0 < i) (ha : n+r+i = a) :
    Close n (Disjoint.mix r i x) (geom (pderiv i (pderiv r x.P))) := by
  rw [Disjoint.mix,double_host x hr hi (by omega),hx,show a-(r+i)=n by omega,map_add,
    Close,add_sub_cancel_left,map_add,map_add,geom_layer,geom_layer,geo_complete]
  exact dvd_add (dvd_mul_left _ _) (dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _))

theorem mix_top (hx : x.order = a) (hr : 0 < r) (hi : 0 < i) (hn : 0 < n)
    (ha : n+r+i = a) :
    (Disjoint.mix r i x).coeff n =
      (deriv i x).coeff n + ((deriv r x).coeff n +
        X * ∑ j ∈ range n, (Disjoint.mix r i x).coeff j) := by
  have hv := pd_bound (pd_bound (show (wt x.P).natDegree ≤ a-1 by have := x.P_degree;omega) r) i
  have hz : (geom (pderiv i (pderiv r x.P))).coeff n = 0 := by
    rw [geom_coeff,layer,coeff_eq_zero_of_natDegree_lt (hv.trans_lt (by omega)),map_zero]
  conv_lhs =>
    rw [Disjoint.mix,double_host x hr hi (by omega),hx,show a-(r+i)=n by omega,map_add,
      map_add,map_add,geom_layer,geom_layer,geo_complete,coeff_add,hz,zero_add,coeff_add,coeff_add,
      coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow,ite_eq_left rfl,ite_eq_left rfl,
      ite_eq_left rfl,lower_deriv hx hi (by omega),lower_deriv hx hr (by omega)]
  rw [sum_congr rfl (fun j (hj : j ∈ range n) => (mix_prefix hx hr hi ha).coeff (mem_range.mp hj))]

theorem mix_edge (hx : x.order = a) (hy : y.order = a) (hr : 0 < r) (hi : 0 < i)
    (hn : 0 < n) (ha : n+r+i = a) (hc : Close n (Disjoint.mix r i y) (Disjoint.mix r i x)) :
    (Disjoint.mix r i y - Disjoint.mix r i x).coeff n =
      (deriv i y-deriv i x).coeff n + (deriv r y-deriv r x).coeff n := by
  rw [coeff_sub,mix_top hx hr hi hn ha,mix_top hy hr hi hn ha,
    sum_congr rfl (fun j (hj : j ∈ range n) => hc.coeff (mem_range.mp hj)),coeff_sub,coeff_sub]
  ring

end StanleyM3.Three

