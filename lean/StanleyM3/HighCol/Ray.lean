module
public import StanleyM3.HighCol.LabelRows

/-! A one-variable section of the two free marks. For a scalar z set
p_a = -(1+εz)u, p_(a-k) = zu, p_k = 1 and all other labels to zero
after assigning costs. The two-variable bookkeeping becomes a bound on
the powers of u in the coefficient at each t-degree. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree
open M3 (Free Book)
variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z : ℚ} {F : R}
variable {l h u v : Multiset RTree}

def ray (a k ε : ℕ) (Z : ℚ) : R →ₐ[ℚ] ℚ[X] :=
  MvPolynomial.aeval fun i =>
    if i = a then C (-(1+ε*Z))*X
    else if i = a-k then C Z * X
    else if i = k then 1 else 0

def beam (a k ε : ℕ) (d : ℕ → ℕ) (Z : ℚ) : R →+* ℚ[X][X] :=
  (mapRingHom (ray a k ε Z).toRingHom).comp (M3.cost d).toRingHom

theorem beam_coeff (F : R) (i : ℕ) :
    (beam a k ε d Z F).coeff i = ray a k ε Z (M3.part d i F) := coeff_map ..

theorem ray_p (a k ε : ℕ) (Z : ℚ) (i : ℕ) : ray a k ε Z (p i) =
    if i = a then C (-(1+ε*Z))*X
    else if i = a-k then C Z * X
    else if i = k then 1 else 0 := MvPolynomial.aeval_X ..

theorem ray_a (a k ε : ℕ) (Z : ℚ) :
    ray a k ε Z (p a) = C (-(1+ε*Z))*X := by rw [ray_p, ite_eq_left rfl]

theorem ray_b (hp : 0 < k) (hh : 2*k < a) (ε : ℕ) (Z : ℚ) :
    ray a k ε Z (p (a-k)) = C Z * X := by
  rw [ray_p, ite_eq_right (by omega), ite_eq_left rfl]

theorem ray_k (hh : 2*k < a) (ε : ℕ) (Z : ℚ) :
    ray a k ε Z (p k) = 1 := by
  rw [ray_p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem ray_origin (hp : 0 < k) (hh : 2*k < a) (ε η : ℕ) (Z : ℚ) :
    ray a k ε Z (M3.origin a k η) = 1 + C ((η:ℚ)*Z)*X := by
  rw [M3.origin, map_add, map_one, map_mul, map_natCast, ray_b hp hh, map_mul,
    map_natCast, mul_assoc]

theorem ray_zero (a k ε : ℕ) (Z : ℚ) (F : R) :
    (ray a k ε Z F).coeff 0 = (ray a k ε 0 F).coeff 0 := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [ray]
  | add F G hf hg => rw [map_add, map_add, coeff_add, coeff_add, hf, hg]
  | mul_X F i h =>
    rw [map_mul, map_mul, ray_p, ray_p]
    split_ifs <;> simp [← mul_assoc, h]

/-- A monomial at t-degree n and radial degree j has original weight
between nk + j(a-k) and nk + ja, inclusively. -/
theorem ray_layer (hd : Free a k d) (hk : d k = 1) (ε : ℕ) (Z : ℚ) (F : R)
    (hi : i < n*k + j*(a-k) ∨ n*k + j*a < i) :
    ((beam a k ε d Z (layer F i)).coeff n).coeff j = 0 := by
  have hp := hd.pos
  have hh := hd.half
  induction F using MvPolynomial.induction_on generalizing n i j with
  | C q =>
    cases i with
    | succ i => simp [layer, wt, algebraMap_apply, MvPolynomial.algebraMap_eq]
    | zero =>
      cases n <;> cases j
      · simp at hi
      all_goals simp [beam_coeff, M3.part, layer, wt, M3.cost, ray, algebraMap_apply,
        MvPolynomial.algebraMap_eq, coeff_C]
  | add F G hf hg =>
    rw [Connected.layer_add, map_add, coeff_add, coeff_add, hf hi, hg hi, zero_add]
  | mul_X F r ih =>
    rw [layer_mul_p]
    split
    · next hr =>
      rw [beam_coeff, M3.part, Pairing.cost_mul_p]
      split
      · next hcost =>
        rw [map_mul]
        by_cases ha : r = a
        · subst r
          rw [hd.x, Nat.sub_zero, ray_a, ← mul_assoc]
          cases j with
          | zero => exact coeff_mul_X_zero _
          | succ j =>
            rw [coeff_mul_X, coeff_mul_C]
            rw [Nat.succ_mul, Nat.succ_mul] at hi
            exact mul_eq_zero_of_left ((beam_coeff ..) ▸ ih (i := i-a) (n := n) (j := j)
              (by omega)) _
        by_cases hb : r = a-k
        · subst r
          rw [hd.z, Nat.sub_zero, ray_b hp hh, ← mul_assoc]
          cases j with
          | zero => exact coeff_mul_X_zero _
          | succ j =>
            rw [coeff_mul_X, coeff_mul_C]
            rw [Nat.succ_mul, Nat.succ_mul] at hi
            exact mul_eq_zero_of_left ((beam_coeff ..) ▸ ih (i := i-(a-k)) (n := n) (j := j)
              (by omega)) _
        by_cases he : r = k
        · subst r
          rw [hk] at hcost
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
          rw [hk, Nat.succ_sub_one, ray_k hh, mul_one]
          rw [Nat.succ_mul] at hi
          exact (beam_coeff ..) ▸ ih (i := i-k) (n := n) (j := j) (by omega)
        rw [ray_p, ite_eq_right ha, ite_eq_right hb, ite_eq_right he, mul_zero, coeff_zero]
      rw [map_zero, coeff_zero]
    simp


theorem ray_lower (hd : Free a k d) (hk : d k = 1) (ε : ℕ) (Z : ℚ)
    (hF : M3.Agree i F 0) (hj : n*k+j*a < i) :
    ((beam a k ε d Z F).coeff n).coeff j = 0 := by
  rw [StanleyM3.expand (Nat.lt_succ_self (wt F).natDegree), map_sum,
    finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t < i
  · rw [M3.layers_agree hF ht, map_zero, coeff_zero, coeff_zero]
  exact ray_layer hd hk ε Z _ (Or.inr (by omega))

theorem ray_upper (hd : Free a k d) (hk : d k = 1) (ε : ℕ) (Z : ℚ)
    (hF : (wt F).natDegree ≤ i) (hj : i < n*k+j*(a-k)) :
    ((beam a k ε d Z F).coeff n).coeff j = 0 := by
  rw [StanleyM3.expand (Nat.lt_succ_self (wt F).natDegree), map_sum,
    finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_eq_zero fun t ht => ?_
  have := Finset.mem_range.mp ht
  exact ray_layer hd hk ε Z _ (Or.inl (by omega))

theorem ray_degree (hd : Free a k d) (hk : d k = 1) (ε : ℕ) (Z : ℚ)
    (hF : (wt F).natDegree ≤ a) (n : ℕ) :
    ((beam a k ε d Z F).coeff n).natDegree ≤ 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hh := hd.half
  have := Nat.mul_le_mul_right (a-k) (show 2 ≤ j by omega)
  exact ray_upper hd hk ε Z hF (by omega)

theorem ray_tail (hd : Free a k d) (hk : d k = 1) (ε : ℕ) (Z : ℚ)
    (hF : (wt F).natDegree ≤ a) (hn : 1 < n) :
    ((beam a k ε d Z F).coeff n).coeff 1 = 0 := by
  have hh := hd.half
  have hp := hd.pos
  have := Nat.mul_le_mul_right k (show 2 ≤ n by omega)
  exact ray_upper hd hk ε Z hF (by rw [one_mul]; omega)

end StanleyM3.HighCol
