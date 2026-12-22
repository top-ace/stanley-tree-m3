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

def l6 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + z 3 0 (by decide) * z 3 1 (by decide)) * X ^ 1 + C (2 * z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 2 + C (2 * z 3 0 (by decide)) * X ^ 3 + C (1) * X ^ 4
def f6_1 : Polynomial (Low 3) := C (z 3 0 (by decide)) + C (1) * X ^ 1
def f6_2 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) + C (z 3 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
def f6_3 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (2 * z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
def f6_4 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 1 + C (z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
def f6_5 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 2 (by decide) + -1 * z 3 1 (by decide) * z 3 1 (by decide)) + C (-1 * z 3 0 (by decide) * z 3 1 (by decide)) * X ^ 1 + C (z 3 0 (by decide) * z 3 0 (by decide) + -1 * z 3 1 (by decide)) * X ^ 2 + C (z 3 0 (by decide)) * X ^ 3
def f6_7 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 2 (by decide) + -1 * z 3 1 (by decide) * z 3 1 (by decide)) + C (z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) * X ^ 1 + C (-1 * z 3 0 (by decide) * z 3 0 (by decide) + -1 * z 3 1 (by decide)) * X ^ 2
def f6_8 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (-1 * z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (-1 * z 3 0 (by decide)) * X ^ 2
def b6 : Polynomial (Low 3) := f6_1 * f6_2 * f6_3 * f6_4 * f6_5 * f6_7 * f6_8

theorem core6 : l6.map (inc 3) = t6.L := by
  rw [L6]
  simp (config := {decide := true}) only [l6,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

theorem monic6 : l6.Monic :=
  monic_of_injective (inc_injective 3) (by rw [core6]; exact L_monic _)

theorem deg6 : l6.natDegree = 4 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 3),core6,L_degree,order6]

theorem partners6 (y : RTree) (hy : y.order ≤ 4) (hne : y ≠ t6) :
    Supplies t6.D y.D (b6.map (inc 3)) := by
  rcases class4 y hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hv : (f6_1.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _
    left
    have e : t1.D = f6_1.map (inc 3) := by
      rw [D1]
      simp (config := {decide := true}) only [f6_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f6_2.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
    left
    have e : t2.D = f6_2.map (inc 3) := by
      rw [D2]
      simp (config := {decide := true}) only [f6_2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f6_3.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    left
    have e : t3.D = f6_3.map (inc 3) := by
      rw [D3]
      simp (config := {decide := true}) only [f6_3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f6_4.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    left
    have e : t4.D = f6_4.map (inc 3) := by
      rw [D4]
      simp (config := {decide := true}) only [f6_4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f6_5.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D5,D6]
    simp (config := {decide := true}) only [f6_5,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · exact (hne rfl).elim
  · have hv : (f6_7.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D7,D6]
    simp (config := {decide := true}) only [f6_7,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · have hv : (f6_8.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_left _ _
    refine Or.inr ⟨_,1,?_,hv⟩
    rw [D8,D6]
    simp (config := {decide := true}) only [f6_8,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring

theorem bound6 : (derivative l6 * b6).natDegree ≤ 19 := by
  have ha : b6.natDegree ≤ 16 := by
    unfold b6 f6_1 f6_2 f6_3 f6_4 f6_5 f6_7 f6_8
    compute_degree!
  have hb := natDegree_derivative_le l6
  rw [deg6] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

def c6 : F[X] := C (18) * X ^ 1 + C (13) * X ^ 2 + C (4) * X ^ 3 + C (1) * X ^ 4
def h6_0 : F[X] := C (79) * X ^ 0 + C (29) * X ^ 1 + C (40) * X ^ 2 + C (10) * X ^ 3
def h6_1 : F[X] := C (77) * X ^ 0 + C (91) * X ^ 2 + C (93) * X ^ 3
def h6_2 : F[X] := C (37) * X ^ 0 + C (70) * X ^ 1 + C (51) * X ^ 2 + C (59) * X ^ 3
def h6_3 : F[X] := C (48) * X ^ 0 + C (91) * X ^ 1 + C (58) * X ^ 2 + C (26) * X ^ 3
def h6_4 : F[X] := C (28) * X ^ 0 + C (69) * X ^ 1 + C (54) * X ^ 2 + C (43) * X ^ 3

theorem specL6 : l6.map (sample 3) = c6 := by
  simp (config := {decide := true}) only [l6,c6,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

theorem specB6 : (derivative l6 * b6).map (sample 3) = h6_0 + c6 * (h6_1 + c6 * (h6_2 + c6 * (h6_3 + c6 * (h6_4)))) := by
  rw [Polynomial.map_mul, ← derivative_map, specL6]
  calc
    _ = (h6_0 + c6 * (h6_1 + c6 * (h6_2 + c6 * (h6_3 + c6 * (h6_4))))) + 101 * (922177 + -1251541 * X + -24168423 * X ^ 2 + -42485172 * X ^ 3 + -25823105 * X ^ 4 + -3268133 * X ^ 5 + 4833792 * X ^ 6 + 3733499 * X ^ 7 + 852267 * X ^ 8 + -420740 * X ^ 9 + -538659 * X ^ 10 + -335347 * X ^ 11 + -139028 * X ^ 12 + -43695 * X ^ 13 + -10476 * X ^ 14 + -1676 * X ^ 15 + -148 * X ^ 16 + 19 * X ^ 17 + 10 * X ^ 18 + X ^ 19) := by
      simp (config := {decide := true}) only [b6,f6_1,f6_2,f6_3,f6_4,f6_5,f6_7,f6_8,c6,h6_0,h6_1,h6_2,h6_3,h6_4,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

theorem degree_preserved6 :
    (derivative l6 * b6).natDegree = 19 ∧
    ((derivative l6 * b6).map (sample 3)).natDegree = 19 := by
  have h : ((derivative l6 * b6).map (sample 3)).coeff 19 = 43 := by
    have e : (derivative l6 * b6).map (sample 3) = C (79) * X ^ 0 + C (1) * X ^ 1 + C (1) * X ^ 3 + C (74) * X ^ 4 + C (70) * X ^ 5 + C (70) * X ^ 6 + C (62) * X ^ 7 + C (41) * X ^ 8 + C (71) * X ^ 9 + C (51) * X ^ 10 + C (8) * X ^ 11 + C (50) * X ^ 12 + C (71) * X ^ 13 + C (87) * X ^ 14 + C (99) * X ^ 15 + C (65) * X ^ 16 + C (25) * X ^ 17 + C (35) * X ^ 18 + C (43) * X ^ 19 := by
      rw [specB6]
      calc
        (h6_0 + c6 * (h6_1 + c6 * (h6_2 + c6 * (h6_3 + c6 * (h6_4))))) = (C (79) * X ^ 0 + C (1) * X ^ 1 + C (1) * X ^ 3 + C (74) * X ^ 4 + C (70) * X ^ 5 + C (70) * X ^ 6 + C (62) * X ^ 7 + C (41) * X ^ 8 + C (71) * X ^ 9 + C (51) * X ^ 10 + C (8) * X ^ 11 + C (50) * X ^ 12 + C (71) * X ^ 13 + C (87) * X ^ 14 + C (99) * X ^ 15 + C (65) * X ^ 16 + C (25) * X ^ 17 + C (35) * X ^ 18 + C (43) * X ^ 19) + 101 * (14 * X + 129 * X ^ 2 + 3187 * X ^ 3 + 40993 * X ^ 4 + 177417 * X ^ 5 + 405460 * X ^ 6 + 622365 * X ^ 7 + 700928 * X ^ 8 + 602785 * X ^ 9 + 408030 * X ^ 10 + 222285 * X ^ 11 + 98692 * X ^ 12 + 35924 * X ^ 13 + 10707 * X ^ 14 + 2585 * X ^ 15 + 495 * X ^ 16 + 72 * X ^ 17 + 7 * X ^ 18) := by
          simp (config := {decide := true}) only [c6,h6_0,h6_1,h6_2,h6_3,h6_4,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 3) (p := derivative l6 * b6)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound6) (h.symm ▸ (by decide : (43 : F) ≠ 0))
  exact ⟨le_antisymm bound6 (hb.ge.trans ha),hb⟩

theorem columns6 :
    column c6 (h6_0 + c6 * (h6_1 + c6 * (h6_2 + c6 * (h6_3 + c6 * (h6_4))))) 0 = left6 ∧
    column c6 (h6_0 + c6 * (h6_1 + c6 * (h6_2 + c6 * (h6_3 + c6 * (h6_4))))) 1 = right6 := by
  have hm : c6.Monic := specL6 ▸ monic6.map _
  have hd : c6.natDegree = 4 := by rw [← specL6,monic6.natDegree_map,deg6]
  have h0 : h6_0.natDegree < c6.natDegree := by rw [hd]; unfold h6_0; compute_degree!
  have h1 : h6_1.natDegree < c6.natDegree := by rw [hd]; unfold h6_1; compute_degree!
  have h2 : h6_2.natDegree < c6.natDegree := by rw [hd]; unfold h6_2; compute_degree!
  have h3 : h6_3.natDegree < c6.natDegree := by rw [hd]; unfold h6_3; compute_degree!
  have h4 : h6_4.natDegree < c6.natDegree := by rw [hd]; unfold h6_4; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1,column_low hm h2,column_low hm h3,column_low hm h4]
  simp (config := {decide := true}) only [h6_0,h6_1,h6_2,h6_3,h6_4,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left6,right6]
  all_goals constructor <;> ring

theorem row6 : Row t6 3 l6 b6 4 0 1 := by
  refine ⟨order6,core6,monic6,deg6,partners6,bound6.trans_lt (by decide),?_,?_⟩
  · rw [specL6,specB6,columns6.1]
    have e : left6 = C (79) * X ^ 0 + C (77) * X ^ 1 + C (37) * X ^ 2 + C (48) * X ^ 3 + C (28) * X ^ 4 := by simp (config := {decide := true}) only [left6,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL6,specB6,columns6.1,columns6.2]
    exact coprime6

end StanleyM3.HFT.Small
