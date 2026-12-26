module
public import StanleyM3.Three.AllComplete
public import StanleyM3.Disjoint.AlphaOrder

/-! A branch accommodates at most two marks of size at least r.
A mark of size at least z uses both places, since z+r>a. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {z : ℕ} {S : Finset ℕ} {d' : ℕ → ℕ}

structure Band (a r z : ℕ) (S : Finset ℕ) : Prop where
  big : 1 < r
  high : z+r > a
  triple : 3*r > a
  ordered : r < z
  top : z ≤ a
  mem : r ∈ S
  prev : z ∈ S
  bounded : ∀ i ∈ S, r ≤ i ∧ i ≤ a

def charge (r z i : ℕ) := if i < r then 0 else if i < z then 1 else 2
def slots (r z i : ℕ) := if i < r then 0 else if i < z ∧ i < 2*r then 1 else 2

theorem slots_mono (hi : i ≤ j) : slots r z i ≤ slots r z j := by
  unfold slots;split_ifs <;> omega

theorem slots_step (ha : 3*r>a) (hz : z+r>a) (hi : i ≤ j) (hj : j ≤ a) :
    slots r z (j-i) + charge r z i ≤ slots r z j := by
  unfold slots charge;split_ifs <;> omega

theorem slots_bound (i : ℕ) : slots r z i ≤ 2 := by unfold slots;split_ifs <;> omega

namespace Band
variable (w : Band a r z S)
include w

theorem above (hi : i ∈ S) : 1 < i := w.big.trans_le (w.bounded _ hi).1

theorem free_sparse (hd : d' 0 = 0) (he : d' 1 = 0) (hd' : ∀ i, d' i ≤ charge r z i)
    (F : R) (hi : i ≤ a) : Sparse d' (slots r z i) (free S (layer F i)) := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C x =>
    have hc : wt (MvPolynomial.C x : R) = C (MvPolynomial.C x) := by
      simp [wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
    rw [layer,hc,coeff_C]
    split
    · have hn : free S (MvPolynomial.C x) = C (MvPolynomial.C x) := by
        simp [free,moved,algebraMap_apply,MvPolynomial.algebraMap_eq]
      rw [hn]
      exact Sparse.constant (by simp [Thin,cost,algebraMap_apply,MvPolynomial.algebraMap_eq])
    rw [map_zero];exact Sparse.zero _ _
  | add A B hA hB =>
    rw [Connected.layer_add,map_add]
    exact (hA hi).add (hB hi)
  | mul_X F j ih =>
    rw [layer_mul_p]
    split
    · next hj =>
      have hp : Sparse d' (charge r z j) (free S (StanleyM3.p j)) := by
        rw [free_p]
        apply Sparse.add
        · intro n
          rw [coeff_C_mul_X_pow]
          split
          · rw [Thin,cost_encoded hd he,natDegree_C];omega
          simp [Thin]
        split
        · exact Sparse.constant (by rw [Thin,cost_p];exact
            (natDegree_C_mul_X_pow_le ..).trans (hd' j))
        exact Sparse.zero _ _
      rw [map_mul]
      exact ((ih (by omega)).mul hp).mono (slots_step w.triple w.high hj hi)
    rw [map_zero];exact Sparse.zero _ _

theorem sparse (hd : d' 0 = 0) (he : d' 1 = 0) (hd' : ∀ i, d' i ≤ charge r z i)
    (hf : (wt F).natDegree ≤ a) :
    Sparse d' (slots r z (wt F).natDegree) (free S F) := by
  let n := (wt F).natDegree
  conv_rhs => rw [expand (Nat.lt_succ_self n : (wt F).natDegree < n+1),map_sum]
  apply Sparse.sum
  intro i hi
  have hl : i ≤ (wt F).natDegree := Nat.le_of_lt_succ (mem_range.mp hi)
  exact (w.free_sparse hd he hd' F (hl.trans hf)).mono (slots_mono hl)

end Band
end StanleyM3.Three

