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

def l4 : Polynomial (Low 2) := C (z 2 0 (by decide) * z 2 0 (by decide) + z 2 1 (by decide)) * X ^ 1 + C (z 2 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
def f4_1 : Polynomial (Low 2) := C (z 2 0 (by decide)) + C (1) * X ^ 1
def f4_2 : Polynomial (Low 2) := C (z 2 0 (by decide) * z 2 0 (by decide) + z 2 1 (by decide)) + C (z 2 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
def f4_3 : Polynomial (Low 2) := C (-1 * z 2 1 (by decide)) + C (z 2 0 (by decide)) * X ^ 1
def b4 : Polynomial (Low 2) := f4_1 * f4_2 * f4_3

theorem core4 : l4.map (inc 2) = t4.L := by
  rw [L4]
  simp (config := {decide := true}) only [l4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

theorem monic4 : l4.Monic :=
  monic_of_injective (inc_injective 2) (by rw [core4]; exact L_monic _)

theorem deg4 : l4.natDegree = 3 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 2),core4,L_degree,order4]

theorem partners4 (y : RTree) (hy : y.order ≤ 3) (hne : y ≠ t4) :
    Supplies t4.D y.D (b4.map (inc 2)) := by
  rcases class3 y hy with rfl|rfl|rfl|rfl
  · have hv : (f4_1.map (inc 2)) ∣ b4.map (inc 2) := by
      unfold b4
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
    left
    have e : t1.D = f4_1.map (inc 2) := by
      rw [D1]
      simp (config := {decide := true}) only [f4_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f4_2.map (inc 2)) ∣ b4.map (inc 2) := by
      unfold b4
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    left
    have e : t2.D = f4_2.map (inc 2) := by
      rw [D2]
      simp (config := {decide := true}) only [f4_2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f4_3.map (inc 2)) ∣ b4.map (inc 2) := by
      unfold b4
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_left _ _
    refine Or.inr ⟨_,1,?_,hv⟩
    rw [D3,D4]
    simp (config := {decide := true}) only [f4_3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · exact (hne rfl).elim

theorem bound4 : (derivative l4 * b4).natDegree ≤ 6 := by
  have ha : b4.natDegree ≤ 4 := by
    unfold b4 f4_1 f4_2 f4_3
    compute_degree!
  have hb := natDegree_derivative_le l4
  rw [deg4] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

def c4 : F[X] := C (9) * X ^ 1 + C (2) * X ^ 2 + C (1) * X ^ 3
def h4_0 : F[X] := C (99) * X ^ 0 + C (22) * X ^ 1 + C (11) * X ^ 2
def h4_1 : F[X] := C (52) * X ^ 0 + C (31) * X ^ 1 + C (94) * X ^ 2
def h4_2 : F[X] := C (6) * X ^ 0

theorem specL4 : l4.map (sample 2) = c4 := by
  simp (config := {decide := true}) only [l4,c4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

theorem specB4 : (derivative l4 * b4).map (sample 2) = h4_0 + c4 * (h4_1 + c4 * (h4_2)) := by
  rw [Polynomial.map_mul, ← derivative_map, specL4]
  calc
    _ = (h4_0 + c4 * (h4_1 + c4 * (h4_2))) + 101 * (-9 + -11 * X + -12 * X ^ 2 + -12 * X ^ 3 + -3 * X ^ 4 + -1 * X ^ 5) := by
      simp (config := {decide := true}) only [b4,f4_1,f4_2,f4_3,c4,h4_0,h4_1,h4_2,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

theorem degree_preserved4 :
    (derivative l4 * b4).natDegree = 6 ∧
    ((derivative l4 * b4).map (sample 2)).natDegree = 6 := by
  have h : ((derivative l4 * b4).map (sample 2)).coeff 6 = 6 := by
    have e : (derivative l4 * b4).map (sample 2) = C (99) * X ^ 0 + C (86) * X ^ 1 + C (72) * X ^ 2 + C (65) * X ^ 3 + C (48) * X ^ 4 + C (17) * X ^ 5 + C (6) * X ^ 6 := by
      rw [specB4]
      calc
        (h4_0 + c4 * (h4_1 + c4 * (h4_2))) = (C (99) * X ^ 0 + C (86) * X ^ 1 + C (72) * X ^ 2 + C (65) * X ^ 3 + C (48) * X ^ 4 + C (17) * X ^ 5 + C (6) * X ^ 6) + 101 * (4 * X + 8 * X ^ 2 + 11 * X ^ 3 + 3 * X ^ 4 + X ^ 5) := by
          simp (config := {decide := true}) only [c4,h4_0,h4_1,h4_2,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 2) (p := derivative l4 * b4)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound4) (h.symm ▸ (by decide : (6 : F) ≠ 0))
  exact ⟨le_antisymm bound4 (hb.ge.trans ha),hb⟩

theorem columns4 :
    column c4 (h4_0 + c4 * (h4_1 + c4 * (h4_2))) 0 = left4 ∧
    column c4 (h4_0 + c4 * (h4_1 + c4 * (h4_2))) 1 = right4 := by
  have hm : c4.Monic := specL4 ▸ monic4.map _
  have hd : c4.natDegree = 3 := by rw [← specL4,monic4.natDegree_map,deg4]
  have h0 : h4_0.natDegree < c4.natDegree := by rw [hd]; unfold h4_0; compute_degree!
  have h1 : h4_1.natDegree < c4.natDegree := by rw [hd]; unfold h4_1; compute_degree!
  have h2 : h4_2.natDegree < c4.natDegree := by rw [hd]; unfold h4_2; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1,column_low hm h2]
  simp (config := {decide := true}) only [h4_0,h4_1,h4_2,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left4,right4]
  all_goals constructor <;> ring

theorem row4 : Row t4 2 l4 b4 2 0 1 := by
  refine ⟨order4,core4,monic4,deg4,partners4,bound4.trans_lt (by decide),?_,?_⟩
  · rw [specL4,specB4,columns4.1]
    have e : left4 = C (99) * X ^ 0 + C (52) * X ^ 1 + C (6) * X ^ 2 := by simp (config := {decide := true}) only [left4,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL4,specB4,columns4.1,columns4.2]
    exact coprime4

end StanleyM3.HFT.Small
