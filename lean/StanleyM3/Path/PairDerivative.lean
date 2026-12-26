module
public import StanleyM3.Path.PairCount

/-! Differentiate before taking the constant term. This makes the two
choices ordered and avoids a separate product rule on the diagonal. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree Centroid MvPolynomial
open Connected (pderiv_layer pderiv_complete layer_Q_top)

variable {x : RTree} {v w i : ℕ}

def second (f : R) (v w : ℕ) : ℚ := constantCoeff (pderiv w (pderiv v f))

theorem second_coeff (f : R) (v w : ℕ) :
    second f v w = f.coeff (Finsupp.single v 1 + Finsupp.single w 1) *
      if v = w then 2 else 1 := by
  rw [second, single_deriv, coeff_pderiv, add_comm (Finsupp.single w 1)]
  by_cases h : v = w
  · subst v
    simp [one_add_one_eq_two]
  simp [h]

theorem second_layer (f : R) (v w i : ℕ) :
    second (layer f i) v w = if v + w = i then second f v w else 0 := by
  rw [second, pderiv_layer]
  split
  · rw [pderiv_layer]
    split
    · rw [constant_layer, second]
      split_ifs <;> first | omega | rfl
    · rw [map_zero, ite_eq_right (by omega)]
  rw [map_zero, map_zero, ite_eq_right (by omega)]

theorem second_add (f g : R) (v w : ℕ) :
    second (f + g) v w = second f v w + second g v w := by
  simp [second]

theorem second_mul (f g : R) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (v w : ℕ) :
    second (f * g) v w = second f v w + second g v w +
      f.coeff (Finsupp.single v 1) * g.coeff (Finsupp.single w 1) +
      f.coeff (Finsupp.single w 1) * g.coeff (Finsupp.single v 1) := by
  rw [second, pderiv_mul, map_add (pderiv w), pderiv_mul, pderiv_mul]
  simp only [map_add, map_mul, hf, hg, ← single_deriv, second]
  ring

theorem second_P_zero (h : x.order ≤ v + w) : second x.P v w = 0 := by
  have hz : layer x.P (v+w) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (x.P_degree.trans_le h)
  have hh := second_layer x.P v w (v+w)
  rw [hz, ite_eq_left rfl] at hh
  exact hh.symm.trans (by simp [second])

theorem second_U (x : RTree) (hv : 0 < v) (hw : 0 < w) :
    second x.U v w = if v + w = x.order then (number x v : ℚ) + number x w else 0 := by
  split
  · next he =>
    rw [second, U, pderiv_complete _ hv (by omega), show x.order - v = w by omega,
      map_add (pderiv w), pderiv_layer, ite_eq_left le_rfl, pderiv_complete _ hw le_rfl,
      Nat.sub_self, map_add, map_add, constant_layer, constant_layer, ite_eq_left rfl,
      ite_eq_left rfl, single_deriv, single_deriv, number_coeff, number_coeff]
    simp [complete, add_comm]
  · next he =>
    rw [← layer_Q_top, second_layer, ite_eq_right he]

theorem second_P (x : RTree) (hv : 0 < v) (hw : 0 < w) :
    second x.P v w = tally (descendants x) v w := by
  induction x using RTree.induction with
  | h s ih =>
    induction s using Multiset.induction_on with
    | empty =>
      simp [second, tally, descendants_node, countOrder, pairsIn]
    | @cons z s hs =>
      have hz := ih z (Multiset.mem_cons_self ..)
      have h := hs fun y hy => ih y (Multiset.mem_cons_of_mem hy)
      have hp : (node (z ::ₘ s)).P = z.Q * (node s).P := by simp
      rw [hp, desc_cons, tally_add, second_mul _ _ (constant_Q z) (constant_P _), h,
        Centroid.coeff_Q, Centroid.coeff_Q, Centroid.coeff_P, Centroid.coeff_P, Q_eq,
        second_add, hz, second_U z hv hw, tally_below]
      rfl

theorem second_Q (x : RTree) (hv : 0 < v) (hw : 0 < w) :
    second x.Q v w = tally (below x) v w := by
  rw [Q_eq, second_add, second_P x hv hw, second_U x hv hw, tally_below]

end StanleyM3.Path
