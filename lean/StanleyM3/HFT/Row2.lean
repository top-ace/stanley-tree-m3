module
public import StanleyM3.HFT.Expansions

/-! Explicit identities for the eight unordered trees in the small-index table. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Small
open RTree Polynomial
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2000000

open Cert

def l2 : Polynomial (Low 1) := C (z 1 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
def f2_1 : Polynomial (Low 1) := C (z 1 0 (by decide)) + C (1) * X ^ 1
def b2 : Polynomial (Low 1) := f2_1

theorem core2 : l2.map (inc 1) = t2.L := by
  rw [L2]
  simp (config := {decide := true}) only [l2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

theorem monic2 : l2.Monic :=
  monic_of_injective (inc_injective 1) (by rw [core2]; exact L_monic _)

theorem deg2 : l2.natDegree = 2 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 1),core2,L_degree,order2]

theorem partners2 (y : RTree) (hy : y.order ≤ 2) (hne : y ≠ t2) :
    Supplies t2.D y.D (b2.map (inc 1)) := by
  rcases class2 y hy with rfl|rfl
  · have hv : (f2_1.map (inc 1)) ∣ b2.map (inc 1) := by
      unfold b2
      repeat' rw [Polynomial.map_mul]
      exact dvd_refl _
    left
    have e : t1.D = f2_1.map (inc 1) := by
      rw [D1]
      simp (config := {decide := true}) only [f2_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · exact (hne rfl).elim

theorem bound2 : (derivative l2 * b2).natDegree ≤ 2 := by
  have ha : b2.natDegree ≤ 1 := by
    unfold b2 f2_1
    compute_degree!
  have hb := natDegree_derivative_le l2
  rw [deg2] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

def c2 : F[X] := C (2) * X ^ 1 + C (1) * X ^ 2
def h2_0 : F[X] := C (4) * X ^ 0 + C (2) * X ^ 1
def h2_1 : F[X] := C (2) * X ^ 0

theorem specL2 : l2.map (sample 1) = c2 := by
  simp (config := {decide := true}) only [l2,c2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

theorem specB2 : (derivative l2 * b2).map (sample 1) = h2_0 + c2 * (h2_1) := by
  rw [Polynomial.map_mul, ← derivative_map, specL2]
  calc
    _ = (h2_0 + c2 * (h2_1)) + 101 * (0) := by
      simp (config := {decide := true}) only [b2,f2_1,c2,h2_0,h2_1,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

theorem degree_preserved2 :
    (derivative l2 * b2).natDegree = 2 ∧
    ((derivative l2 * b2).map (sample 1)).natDegree = 2 := by
  have h : ((derivative l2 * b2).map (sample 1)).coeff 2 = 2 := by
    have e : (derivative l2 * b2).map (sample 1) = C (4) * X ^ 0 + C (6) * X ^ 1 + C (2) * X ^ 2 := by
      rw [specB2]
      calc
        (h2_0 + c2 * (h2_1)) = (C (4) * X ^ 0 + C (6) * X ^ 1 + C (2) * X ^ 2) + 101 * (0) := by
          simp (config := {decide := true}) only [c2,h2_0,h2_1,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 1) (p := derivative l2 * b2)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound2) (h.symm ▸ (by decide : (2 : F) ≠ 0))
  exact ⟨le_antisymm bound2 (hb.ge.trans ha),hb⟩

theorem columns2 :
    column c2 (h2_0 + c2 * (h2_1)) 0 = left2 ∧
    column c2 (h2_0 + c2 * (h2_1)) 1 = right2 := by
  have hm : c2.Monic := specL2 ▸ monic2.map _
  have hd : c2.natDegree = 2 := by rw [← specL2,monic2.natDegree_map,deg2]
  have h0 : h2_0.natDegree < c2.natDegree := by rw [hd]; unfold h2_0; compute_degree!
  have h1 : h2_1.natDegree < c2.natDegree := by rw [hd]; unfold h2_1; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1]
  simp (config := {decide := true}) only [h2_0,h2_1,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left2,right2]
  all_goals constructor <;> ring

theorem row2 : Row t2 1 l2 b2 1 0 1 := by
  refine ⟨order2,core2,monic2,deg2,partners2,bound2.trans_lt (by decide),?_,?_⟩
  · rw [specL2,specB2,columns2.1]
    have e : left2 = C (4) * X ^ 0 + C (2) * X ^ 1 := by simp (config := {decide := true}) only [left2,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL2,specB2,columns2.1,columns2.2]
    exact coprime2

end StanleyM3.HFT.Small
