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

def l1 : Polynomial (Low 0) := C (1) * X ^ 1
def b1 : Polynomial (Low 0) := 1

theorem core1 : l1.map (inc 0) = t1.L := by
  rw [L1]
  simp (config := {decide := true}) only [l1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

theorem monic1 : l1.Monic :=
  monic_of_injective (inc_injective 0) (by rw [core1]; exact L_monic _)

theorem deg1 : l1.natDegree = 1 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 0),core1,L_degree,order1]

theorem partners1 (y : RTree) (hy : y.order ≤ 1) (hne : y ≠ t1) :
    Supplies t1.D y.D (b1.map (inc 0)) := by
  rcases class1 y hy with rfl
  · exact (hne rfl).elim

theorem bound1 : (derivative l1 * b1).natDegree ≤ 0 := by
  have ha : b1.natDegree ≤ 0 := by
    unfold b1 
    compute_degree!
  have hb := natDegree_derivative_le l1
  rw [deg1] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

def c1 : F[X] := C (1) * X ^ 1
def h1_0 : F[X] := C (1) * X ^ 0

theorem specL1 : l1.map (sample 0) = c1 := by
  simp (config := {decide := true}) only [l1,c1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

theorem specB1 : (derivative l1 * b1).map (sample 0) = h1_0 := by
  rw [Polynomial.map_mul, ← derivative_map, specL1]
  calc
    _ = (h1_0) + 101 * (0) := by
      simp (config := {decide := true}) only [b1,c1,h1_0,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

theorem degree_preserved1 :
    (derivative l1 * b1).natDegree = 0 ∧
    ((derivative l1 * b1).map (sample 0)).natDegree = 0 := by
  have h : ((derivative l1 * b1).map (sample 0)).coeff 0 = 1 := by
    have e : (derivative l1 * b1).map (sample 0) = C (1) * X ^ 0 := by
      rw [specB1]
      calc
        (h1_0) = (C (1) * X ^ 0) + 101 * (0) := by
          simp (config := {decide := true}) only [c1,h1_0,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 0) (p := derivative l1 * b1)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound1) (h.symm ▸ (by decide : (1 : F) ≠ 0))
  exact ⟨le_antisymm bound1 (hb.ge.trans ha),hb⟩

theorem columns1 :
    column c1 (h1_0) 0 = left1 ∧
    column c1 (h1_0) 0 = right1 := by
  have hm : c1.Monic := specL1 ▸ monic1.map _
  have hd : c1.natDegree = 1 := by rw [← specL1,monic1.natDegree_map,deg1]
  have h0 : h1_0.natDegree < c1.natDegree := by rw [hd]; unfold h1_0; compute_degree!
  simp (config := {decide := true}) only [column_low hm h0]
  simp (config := {decide := true}) only [h1_0,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left1,right1]
  all_goals constructor <;> ring

theorem row1 : Row t1 0 l1 b1 0 0 0 := by
  refine ⟨order1,core1,monic1,deg1,partners1,bound1.trans_lt (by decide),?_,?_⟩
  · rw [specL1,specB1,columns1.1]
    have e : left1 = C (1) * X ^ 0 := by simp (config := {decide := true}) only [left1,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL1,specB1,columns1.1]
    exact coprime1

end StanleyM3.HFT.Small
