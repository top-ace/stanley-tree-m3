module
public import StanleyM3.HighCol.Cost

/-! Geometric specialization detects rooted types. In weights strictly
less than d each ordinary component is a scalar times ξ^h v^i, so a
nonzero difference between equal-order segments has at least two weights. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree M3 HFT.High
variable {d i j r n a h : ℕ} {F G : R} {x y : RTree}

def ones : R →+* ℚ := MvPolynomial.eval fun _ => 1

theorem bar_cost (F : R) (d : ℕ) : (cost d F).map ones = barR F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [algebraMap_apply, ones, MvPolynomial.algebraMap_eq, barR]
  | add F G ih hg => rw [map_add, Polynomial.map_add, ih, hg, map_add]
  | mul_X F i ih =>
    rw [map_mul, cost_p, Polynomial.map_mul, ih, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C, map_mul, bar_p]
    have hv : ones (low d i) = 1 := by unfold low; split <;> simp [ones, p]
    rw [hv, map_one, one_mul]

theorem bar_part (d h : ℕ) (F : R) : ones (part d h F) = (barR F).coeff h := by
  rw [← bar_cost F d, coeff_map]
  rfl

theorem cost_P_injective (d : ℕ) (ho : x.order = y.order) (he : cost d x.P = cost d y.P) :
    x = y := by
  apply Path.geometric_prefix ho
  intro i _
  have h : cost d (x.P-y.P) = 0 := by rw [map_sub, he, sub_self]
  ext k
  rw [← bar_part d, ← layer_part, part, h, coeff_zero]
  simp [layer]

theorem bar_P (x : RTree) : barR x.P = (1+X)^(x.order-1) := by
  induction x using RTree.induction with
  | h s ih =>
    rw [P_node, order_node, Nat.add_sub_cancel]
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons y s h =>
      have hy := ih y (Multiset.mem_cons_self ..)
      have hs := h (fun z hz => ih z (Multiset.mem_cons_of_mem hz))
      rw [forest_cons, total_cons, map_mul, hs, pow_add, Q_eq, map_add, hy,
        bar_completion, (barred_values _).2]
      have he : (1+X : ℚ[X])^y.order = (1+X)^(y.order-1) * (1+X) :=
        (congrArg (fun i => (1+X : ℚ[X])^i) (Nat.sub_add_cancel y.order_pos).symm).trans
          (pow_succ ..)
      rw [he]
      ring

theorem low_part (F : R) (hi : i < d) (h : ℕ) :
    part d h (layer F i) =
      p 1 ^ i * p 0 ^ h * MvPolynomial.C ((barR (layer F i)).coeff h) := by
  induction F using MvPolynomial.induction_on generalizing h i with
  | C a =>
    cases i <;> cases h <;>
      simp [part, layer, wt, barR, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add F G ih hg =>
    rw [Connected.layer_add, part_add, ih hi, hg hi, map_add, coeff_add, map_add, mul_add]
  | mul_X F j ih =>
    rw [layer_mul_p]
    split
    · next hj =>
      cases h with
      | zero =>
        rw [part_zero, map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero,
          map_mul, bar_p, coeff_mul_X_zero, map_zero, mul_zero]
      | succ h =>
        rw [part_mul_p, ih (by omega), low, ite_eq_left (by omega), map_mul, bar_p, coeff_mul_X]
        have he : p 1 ^ i = p 1 ^ (i-j) * p 1 ^ j :=
          (congrArg (fun k => p 1 ^ k) (Nat.sub_add_cancel hj).symm).trans (pow_add ..)
        rw [he, pow_succ]
        ring
    simp [part]

theorem low_detect (F : R) (hi : i < d) (h : ℕ) :
    layer (part d h F) i ≠ 0 ↔ (barR (layer F i)).coeff h ≠ 0 := by
  rw [layer_part, low_part F hi]
  simp [p, MvPolynomial.X_ne_zero]

theorem part_degree_lt (d h : ℕ) (ho : x.order = y.order) :
    (wt (part d h (x.P-y.P))).natDegree < x.order := by
  refine (part_degree d h _).trans_lt ?_
  rw [map_sub]
  exact (natDegree_sub_le ..).trans_lt
    (max_lt_iff.mpr ⟨x.P_degree, y.P_degree.trans_eq ho.symm⟩)

theorem part_P_layer_zero (d h : ℕ) (x y : RTree) :
    layer (part d h (x.P-y.P)) 0 = 0 := by
  rw [layer_part, Path.layer_sub, P_zero, P_zero, sub_self, part, map_zero, coeff_zero]

theorem two_weights (hx : x.order ≤ d) (hy : y.order = x.order)
    (hne : part d h (x.P-y.P) ≠ 0) :
    ∃ b B, 0 < b ∧ b < B ∧ B < d ∧
      layer (part d h (x.P-y.P)) b ≠ 0 ∧ layer (part d h (x.P-y.P)) B ≠ 0 := by
  let F := x.P-y.P
  have ho := hy.symm
  have hd : (wt F).natDegree < d := by
    unfold F
    rw [map_sub]
    exact (natDegree_sub_le ..).trans_lt
      (max_lt_iff.mpr ⟨x.P_degree.trans_le hx, y.P_degree.trans_le (hy.trans_le hx)⟩)
  have hd' := (part_degree d h F).trans_lt hd
  let i := first (part d h F)
  have hi : layer (part d h F) i ≠ 0 := (starts hne).2
  have hid : i < d := (le_natDegree_of_ne_zero hi).trans_lt hd'
  have hi0 : 0 < i := Nat.pos_of_ne_zero (fun e => hi (e ▸ part_P_layer_zero d h x y))
  have hs : ∑ j ∈ Finset.range d, (barR (layer F j)).coeff h = 0 := by
    rw [← finsetSum_coeff, ← map_sum, ← StanleyM3.expand hd]
    simp [F, bar_P, ho]
  obtain ⟨j, hj, hji, hj'⟩ : ∃ j ∈ Finset.range d, j ≠ i ∧ (barR (layer F j)).coeff h ≠ 0 := by
    by_contra! hn
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hid) hn] at hs
    exact (low_detect F hid h).mp hi hs
  have hjd := Finset.mem_range.mp hj
  have hh := (low_detect F hjd h).mpr hj'
  rcases lt_or_gt_of_ne hji with hjl | hjl
  · exact ⟨j, i, Nat.pos_of_ne_zero (fun e => hh (e ▸ part_P_layer_zero d h x y)), hjl, hid, hh, hi⟩
  exact ⟨i, j, hi0, hjl, hjd, hi, hh⟩

end StanleyM3.HighCol
