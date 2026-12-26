module
public import StanleyM3.Cross.Cluster

/-! Recover coefficients one weight at a time from a matrix whose
initial rows are nonzero multiples of successive powers. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open Pairing (WeightAt)
variable {m n L d i j k : ℕ} {S : Finset (Fin m)} {b t : Fin m}
variable {U V A : Fin m → R} {c : ℕ → R} {M : ℕ → Fin m → R} {r : ℕ → ℕ}

theorem vanishing_test (P : R[X]) (hd : P.natDegree < L)
    (hm : ∀ j < L, ∑ i, U i * A i ^ j = 0) : ∑ i, U i * P.eval (A i) = 0 := by
  simp only [eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  simp_rw [show ∀ i, U i * (P.coeff j * A i ^ j) = P.coeff j*(U i*A i ^ j) by intros;ring]
  rw [← mul_sum,hm j (by have := mem_range.mp hj;omega),mul_zero]

theorem vanish_few (ha : Function.Injective A) (hs : S.card ≤ L) (hz : ∀ i ∉ S,U i = 0)
    (hm : ∀ j < L, ∑ i, U i*A i^j = 0) (b : Fin m) : U b = 0 := by
  by_cases hb : b ∈ S
  · let P := Lagrange.nodal (S.erase b) A
    have hp : P.natDegree < L :=
      (Lagrange.natDegree_nodal.trans_lt (card_erase_lt_of_mem hb)).trans_le hs
    have hn : P.eval (A b) ≠ 0 := by
      rw [show P = _ from rfl,Lagrange.eval_nodal]
      exact prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (ha.ne (mem_erase.mp hi).1.symm)
    have he := vanishing_test P hp hm
    rw [sum_eq_single_of_mem b (mem_univ _)] at he
    · exact (mul_eq_zero.mp he).resolve_right hn
    intro i _ hi
    by_cases h : i ∈ S
    · rw [show P.eval (A i) = 0 from Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨hi,h⟩),mul_zero]
    rw [hz _ h,zero_mul]
  exact hz b hb

theorem weighted_few (ha : Function.Injective A) (hs : S.card ≤ L)
    (hz : ∀ i ∉ S,U i = 0) (hc : ∀ j < L,c j ≠ 0)
    (hM : ∀ j < L, ∀ i, WeightAt (M j i) (r j) (c j*A i^j))
    (hm : ∀ j < L, Agree (n+r j) (∑ i,U i * M j i) 0) (b : Fin m) : Agree n (U b) 0 := by
  apply agree_zero.mpr
  intro k
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    intro hk
    have hu (i) : WeightAt (U i) k (layer (U i) k) :=
      ⟨agree_zero.mpr (fun j hj => ih j hj i (hj.trans hk)),rfl⟩
    apply vanish_few (U:=fun i => layer (U i) k) ha hs
      (fun i hi => by rw [hz i hi];simp [layer]) _ b
    intro j hj
    have he := layers_agree (hm j hj) (Nat.add_lt_add_right hk (r j))
    rw [Pairing.layer_sum] at he
    apply mul_left_cancel₀ (hc j hj)
    rw [mul_zero,mul_sum]
    refine Eq.trans (sum_congr rfl ?_) he
    intro i _
    rw [((hu i).mul (hM j hj i)).value]
    ring

theorem two_zeros (hne : b ≠ t) (hm : 2 ≤ m) :
    ((univ.erase b).erase t).card = m-2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin]
  omega

theorem cancel_weight {F G : R} (hf : Starts d F) (hh : Agree (n+d) (G*F) 0) :
    Agree n G 0 := by
  by_cases he : G = 0
  · rw [he];exact Agree.refl _ _
  have ht := (starts he).mul hf
  have hd := hh.le_first ht.ne
  rw [ht.first_eq] at hd
  exact (starts he).1.mono (by omega)

end StanleyM3.Cross
