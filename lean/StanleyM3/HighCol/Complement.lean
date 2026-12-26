module
public import StanleyM3.HighCol.Main
public import StanleyM3.M3.FreeTerms

/-! The free complementary mark p_(a-k). The mixed derivative at k
has no remaining weight and counts exactly the two single-edge choices. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne pderiv_comm)
open M3 (Free slope slope_tail slope_bound slope_const pd_bound)
open Pairing (cost_partial)
variable {a k i j r ε : ℕ} {d : ℕ → ℕ} {x y : RTree} {F : R}

def labelCost (a k i : ℕ) : ℕ :=
  if i = a ∨ i = a-k then 0 else if k ≤ i then 1 else 3

theorem label_free (hp : 0 < k) (hh : 2*k < a) : Free a k (labelCost a k) := by
  refine ⟨hp, hh, by simp [labelCost], by simp [labelCost], ?_⟩
  intro i hi hi'
  unfold labelCost
  split_ifs <;> omega

theorem label_one (hk : k ≤ i) (ha : i < a) (he : i ≠ a-k) : labelCost a k i = 1 := by
  simp [labelCost, hk, ha.ne, he]

theorem label_at (hp : 0 < k) (hh : 2*k < a) : labelCost a k k = 1 :=
  label_one le_rfl (by omega) (by omega)

def freeEntry (a k : ℕ) : RTree → R[X] := scaled (M3.cost (labelCost a k))

theorem cost_injective (d : ℕ → ℕ) : Function.Injective (M3.cost d) :=
  Function.LeftInverse.injective (g := eval 1) (Pairing.cost_eval d)

theorem free_injective (a k : ℕ) (ho : x.order = y.order) :
    freeEntry a k x = freeEntry a k y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have e : M3.tailQ x = M3.tailQ y := cost_injective _ h
  exact (entry_injective (d := 1) ho).mp (congrArg (cost 1) e)

theorem free_zero (hp : 0 < k) (hh : 2*k < a) (hx : x.order = a) :
    (freeEntry a k x).coeff 0 = M3.origin a k (number x (a-k)) :=
  (label_free hp hh).tail hx

theorem linear_zero (hi : 0 < i) (ha : i < x.order) :
    layer (pderiv i x.P) 0 = (number x i : R) := by
  have he := M3.deriv_cut x.P hi ha.le
  rw [HFT.cut_P x le_rfl] at he
  rw [he, M3.cut_zero, Centroid.single_deriv, number_coeff, map_natCast]

theorem complementary (hp : 0 < k) (hh : 2*k < a) (hx : x.order = a) :
    pderiv k (pderiv (a-k) x.Q) = (number x k : R) + number x (a-k) := by
  have h := Connected.pderiv_Q x (j := k) (by omega)
  rw [hx] at h
  have hd : pderiv k (pderiv (a-k) x.P) = 0 :=
    Connected.pderiv_of_degree ((pd_bound (le_refl _) _).trans_lt
      (by have := x.P_degree; omega))
  rw [h, map_add, map_add, hd, add_zero, Connected.pderiv_layer,
    ite_eq_left le_rfl, Nat.sub_self, Connected.pderiv_complete _ hp le_rfl,
    Nat.sub_self, linear_zero hp (by omega), linear_zero (by omega) (by omega)]
  simp [complete]

theorem mixed_on_tail (hp : 0 < k) (hh : 2*k < a) (hx : x.order = a) :
    pderiv k (pderiv (a-k) (M3.tailQ x)) = (number x k : R) + number x (a-k) := by
  rw [slope_tail hx (by omega), slope, complementary hp hh hx]

theorem marked_higher (hp : 0 < k) (hh : 2*k < a) (hx : x.order = a)
    (hi : k < i) (hi' : i < a) (hi'' : i ≠ a-k) :
    pderiv i ((freeEntry a k x).coeff 1) = (number x i : R) := by
  have hd := label_free hp hh
  have h : (wt (slope i x)).natDegree < a-k := (slope_bound hx i).trans_lt (by omega)
  rw [freeEntry, scaled, cost_partial, label_one hi.le hi' hi'', ite_eq_left le_rfl,
    Nat.sub_self, slope_tail hx hi']
  change M3.part _ 0 _ = _
  rw [hd.low h]
  exact (part_zero 1 (pderiv i x.Q)).symm.trans (deriv_Q_const 1 (hi'.trans_eq hx.symm))

theorem marked_k (hd : Free a k d) (hk : d k = 1) (hx : x.order = a) :
    pderiv k ((scaled (M3.cost d) x).coeff 1) = (number x k : R) +
      ((number x k : R) + number x (a-k)) * p (a-k) := by
  have hp := hd.pos
  have hh := hd.half
  have h := (slope_bound hx k).trans (Nat.sub_le _ _)
  rw [scaled, cost_partial, hk, ite_eq_left le_rfl, Nat.sub_self, slope_tail hx (by omega)]
  change M3.part d 0 _ = _
  rw [hd.affine h (by unfold slope; rw [pderiv_comm, M3.top_deriv hx, MvPolynomial.pderiv_one]),
    slope, pderiv_comm, complementary hp hh hx, map_add, map_natCast, map_natCast, map_add,
    map_natCast, map_natCast]
  rw [← part_zero 1, deriv_Q_const 1 (by omega)]

theorem cost_no_constant (d : ℕ → ℕ) (F : R) (hi : 0 < i) :
    MvPolynomial.constantCoeff ((M3.cost d F).coeff i) = 0 := by
  induction F using MvPolynomial.induction_on with
  | C c => cases i <;> simp_all [M3.cost, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add F G h g => rw [map_add, coeff_add, map_add, h, g, zero_add]
  | mul_X F j _ =>
    rw [Pairing.cost_mul_p]
    split <;> simp [p]

theorem marked_z (hp : 0 < k) (hh : 2*k < a) (hx : x.order = a) :
    pderiv (a-k) ((freeEntry a k x).coeff 1) =
      ((number x k : R) + number x (a-k)) * p k := by
  have hd := label_free hp hh
  rw [freeEntry, scaled, cost_partial, hd.z, ite_eq_left (by omega), Nat.sub_zero,
    slope_tail hx (by omega)]
  let F := (M3.cost (labelCost a k) (slope (a-k) x)).coeff 1
  let c : R := (number x k : R) + number x (a-k)
  have hc (i : ℕ) : pderiv i c = 0 := by simp [c]
  have hz : (F - c * p k).vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i
    apply M3.avoids
    rw [map_sub, pderiv_mul, hc, zero_mul, zero_add]
    unfold F
    rw [cost_partial]
    rcases lt_trichotomy i k with hi | rfl | hi
    · rw [ite_eq_right (by unfold labelCost; split_ifs <;> omega), p,
        pderiv_X_of_ne hi.ne', mul_zero, sub_self]
    · rw [label_at hp hh, ite_eq_left le_rfl, Nat.sub_self, slope, complementary hp hh hx,
        p, pderiv_X_self, mul_one]
      simp [c]
    · have he := Connected.pderiv_of_degree ((slope_bound hx (a-k)).trans_lt
        (show a-(a-k) < i by omega))
      rw [he, map_zero, coeff_zero, p, pderiv_X_of_ne hi.ne, mul_zero]
      simp
  have he := MvPolynomial.vars_eq_empty_iff_eq_C.mp hz
  rw [← MvPolynomial.constantCoeff_eq, map_sub, map_mul, p, MvPolynomial.constantCoeff_X,
    mul_zero, sub_zero, show MvPolynomial.constantCoeff F = 0 from
      cost_no_constant _ _ (by decide), map_zero] at he
  exact sub_eq_zero.mp he

theorem marked_z2 (hd : Free a k d) (hx : x.order = a) (n : ℕ) :
    pderiv (a-k) (pderiv (a-k) ((scaled (M3.cost d) x).coeff n)) = 0 := by
  have hp := hd.pos
  have hh := hd.half
  rw [scaled, cost_partial, hd.z, ite_eq_left (by omega), cost_partial, hd.z,
    ite_eq_left (by omega), slope_tail hx (by omega), slope_const hx (by omega), map_zero,
    coeff_zero]

end StanleyM3.HighCol
