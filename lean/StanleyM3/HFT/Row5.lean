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

def l5 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (3 * z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 2 + C (3 * z 3 0 (by decide)) * X ^ 3 + C (1) * X ^ 4
def f5_1 : Polynomial (Low 3) := C (z 3 0 (by decide)) + C (1) * X ^ 1
def f5_2 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) + C (z 3 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
def f5_3 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (2 * z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
def f5_4 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 1 + C (z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
def f5_6 : Polynomial (Low 3) := C (-1 * z 3 0 (by decide) * z 3 2 (by decide) + z 3 1 (by decide) * z 3 1 (by decide)) + C (z 3 0 (by decide) * z 3 1 (by decide)) * X ^ 1 + C (-1 * z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 2 + C (-1 * z 3 0 (by decide)) * X ^ 3
def f5_7 : Polynomial (Low 3) := C (2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (-2 * z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (-1 * z 3 0 (by decide)) * X ^ 2
def f5_8 : Polynomial (Low 3) := C (-1 * z 3 0 (by decide) * z 3 2 (by decide) + z 3 1 (by decide) * z 3 1 (by decide)) + C (2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) * X ^ 1 + C (-2 * z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 2 + C (-2 * z 3 0 (by decide)) * X ^ 3
def b5 : Polynomial (Low 3) := f5_1 * f5_2 * f5_3 * f5_4 * f5_6 * f5_7 * f5_8

theorem core5 : l5.map (inc 3) = t5.L := by
  rw [L5]
  simp (config := {decide := true}) only [l5,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

theorem monic5 : l5.Monic :=
  monic_of_injective (inc_injective 3) (by rw [core5]; exact L_monic _)

theorem deg5 : l5.natDegree = 4 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 3),core5,L_degree,order5]

theorem partners5 (y : RTree) (hy : y.order ≤ 4) (hne : y ≠ t5) :
    Supplies t5.D y.D (b5.map (inc 3)) := by
  rcases class4 y hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hv : (f5_1.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _
    left
    have e : t1.D = f5_1.map (inc 3) := by
      rw [D1]
      simp (config := {decide := true}) only [f5_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f5_2.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
    left
    have e : t2.D = f5_2.map (inc 3) := by
      rw [D2]
      simp (config := {decide := true}) only [f5_2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f5_3.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    left
    have e : t3.D = f5_3.map (inc 3) := by
      rw [D3]
      simp (config := {decide := true}) only [f5_3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f5_4.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    left
    have e : t4.D = f5_4.map (inc 3) := by
      rw [D4]
      simp (config := {decide := true}) only [f5_4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · exact (hne rfl).elim
  · have hv : (f5_6.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D6,D5]
    simp (config := {decide := true}) only [f5_6,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · have hv : (f5_7.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    refine Or.inr ⟨_,1,?_,hv⟩
    rw [D7,D5]
    simp (config := {decide := true}) only [f5_7,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · have hv : (f5_8.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_left _ _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D8,D5]
    simp (config := {decide := true}) only [f5_8,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring

theorem bound5 : (derivative l5 * b5).natDegree ≤ 20 := by
  have ha : b5.natDegree ≤ 17 := by
    unfold b5 f5_1 f5_2 f5_3 f5_4 f5_6 f5_7 f5_8
    compute_degree!
  have hb := natDegree_derivative_le l5
  rw [deg5] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

def c5 : F[X] := C (8) * X ^ 1 + C (12) * X ^ 2 + C (6) * X ^ 3 + C (1) * X ^ 4
def h5_0 : F[X] := C (70) * X ^ 0 + C (4) * X ^ 1 + C (2) * X ^ 2 + C (34) * X ^ 3
def h5_1 : F[X] := C (70) * X ^ 0 + C (80) * X ^ 1 + C (90) * X ^ 2 + C (56) * X ^ 3
def h5_2 : F[X] := C (47) * X ^ 0 + C (45) * X ^ 1 + C (62) * X ^ 2 + C (27) * X ^ 3
def h5_3 : F[X] := C (36) * X ^ 0 + C (70) * X ^ 1 + C (36) * X ^ 2 + C (42) * X ^ 3
def h5_4 : F[X] := C (62) * X ^ 0 + C (41) * X ^ 1 + C (44) * X ^ 2 + C (13) * X ^ 3
def h5_5 : F[X] := C (37) * X ^ 0

theorem specL5 : l5.map (sample 3) = c5 := by
  simp (config := {decide := true}) only [l5,c5,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

theorem specB5 : (derivative l5 * b5).map (sample 3) = h5_0 + c5 * (h5_1 + c5 * (h5_2 + c5 * (h5_3 + c5 * (h5_4 + c5 * (h5_5))))) := by
  rw [Polynomial.map_mul, ← derivative_map, specL5]
  calc
    _ = (h5_0 + c5 * (h5_1 + c5 * (h5_2 + c5 * (h5_3 + c5 * (h5_4 + c5 * (h5_5)))))) + 101 * (605026 + 10566276 * X + 54829202 * X ^ 2 + 119363824 * X ^ 3 + 117888950 * X ^ 4 + 47061284 * X ^ 5 + -6127796 * X ^ 6 + -14964072 * X ^ 7 + -8413905 * X ^ 8 + -3390553 * X ^ 9 + -1311158 * X ^ 10 + -721439 * X ^ 11 + -487506 * X ^ 12 + -274426 * X ^ 13 + -118462 * X ^ 14 + -38836 * X ^ 15 + -9554 * X ^ 16 + -1777 * X ^ 17 + -248 * X ^ 18 + -23 * X ^ 19 + -1 * X ^ 20) := by
      simp (config := {decide := true}) only [b5,f5_1,f5_2,f5_3,f5_4,f5_6,f5_7,f5_8,c5,h5_0,h5_1,h5_2,h5_3,h5_4,h5_5,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

theorem degree_preserved5 :
    (derivative l5 * b5).natDegree = 20 ∧
    ((derivative l5 * b5).map (sample 3)).natDegree = 20 := by
  have h : ((derivative l5 * b5).map (sample 3)).coeff 20 = 37 := by
    have e : (derivative l5 * b5).map (sample 3) = C (70) * X ^ 0 + C (59) * X ^ 1 + C (46) * X ^ 2 + C (49) * X ^ 3 + C (55) * X ^ 4 + C (4) * X ^ 5 + C (98) * X ^ 6 + C (3) * X ^ 7 + C (55) * X ^ 8 + C (13) * X ^ 9 + C (58) * X ^ 10 + C (66) * X ^ 11 + C (48) * X ^ 12 + C (11) * X ^ 13 + C (71) * X ^ 14 + C (95) * X ^ 15 + C (70) * X ^ 16 + C (31) * X ^ 17 + C (39) * X ^ 18 + C (12) * X ^ 19 + C (37) * X ^ 20 := by
      rw [specB5]
      calc
        (h5_0 + c5 * (h5_1 + c5 * (h5_2 + c5 * (h5_3 + c5 * (h5_4 + c5 * (h5_5)))))) = (C (70) * X ^ 0 + C (59) * X ^ 1 + C (46) * X ^ 2 + C (49) * X ^ 3 + C (55) * X ^ 4 + C (4) * X ^ 5 + C (98) * X ^ 6 + C (3) * X ^ 7 + C (55) * X ^ 8 + C (13) * X ^ 9 + C (58) * X ^ 10 + C (66) * X ^ 11 + C (48) * X ^ 12 + C (11) * X ^ 13 + C (71) * X ^ 14 + C (95) * X ^ 15 + C (70) * X ^ 16 + C (31) * X ^ 17 + C (39) * X ^ 18 + C (12) * X ^ 19 + C (37) * X ^ 20) + 101 * (5 * X + 44 * X ^ 2 + 321 * X ^ 3 + 3947 * X ^ 4 + 32504 * X ^ 5 + 149724 * X ^ 6 + 430881 * X ^ 7 + 846284 * X ^ 8 + 1200876 * X ^ 9 + 1276584 * X ^ 10 + 1039981 * X ^ 11 + 657792 * X ^ 12 + 324759 * X ^ 13 + 124941 * X ^ 14 + 37111 * X ^ 15 + 8352 * X ^ 16 + 1378 * X ^ 17 + 157 * X ^ 18 + 11 * X ^ 19) := by
          simp (config := {decide := true}) only [c5,h5_0,h5_1,h5_2,h5_3,h5_4,h5_5,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 3) (p := derivative l5 * b5)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound5) (h.symm ▸ (by decide : (37 : F) ≠ 0))
  exact ⟨le_antisymm bound5 (hb.ge.trans ha),hb⟩

theorem columns5 :
    column c5 (h5_0 + c5 * (h5_1 + c5 * (h5_2 + c5 * (h5_3 + c5 * (h5_4 + c5 * (h5_5)))))) 0 = left5 ∧
    column c5 (h5_0 + c5 * (h5_1 + c5 * (h5_2 + c5 * (h5_3 + c5 * (h5_4 + c5 * (h5_5)))))) 2 = right5 := by
  have hm : c5.Monic := specL5 ▸ monic5.map _
  have hd : c5.natDegree = 4 := by rw [← specL5,monic5.natDegree_map,deg5]
  have h0 : h5_0.natDegree < c5.natDegree := by rw [hd]; unfold h5_0; compute_degree!
  have h1 : h5_1.natDegree < c5.natDegree := by rw [hd]; unfold h5_1; compute_degree!
  have h2 : h5_2.natDegree < c5.natDegree := by rw [hd]; unfold h5_2; compute_degree!
  have h3 : h5_3.natDegree < c5.natDegree := by rw [hd]; unfold h5_3; compute_degree!
  have h4 : h5_4.natDegree < c5.natDegree := by rw [hd]; unfold h5_4; compute_degree!
  have h5 : h5_5.natDegree < c5.natDegree := by rw [hd]; unfold h5_5; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1,column_low hm h2,column_low hm h3,column_low hm h4,column_low hm h5]
  simp (config := {decide := true}) only [h5_0,h5_1,h5_2,h5_3,h5_4,h5_5,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left5,right5]
  all_goals constructor <;> ring

theorem row5 : Row t5 3 l5 b5 5 0 2 := by
  refine ⟨order5,core5,monic5,deg5,partners5,bound5.trans_lt (by decide),?_,?_⟩
  · rw [specL5,specB5,columns5.1]
    have e : left5 = C (70) * X ^ 0 + C (70) * X ^ 1 + C (47) * X ^ 2 + C (36) * X ^ 3 + C (62) * X ^ 4 + C (37) * X ^ 5 := by simp (config := {decide := true}) only [left5,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL5,specB5,columns5.1,columns5.2]
    exact coprime5

end StanleyM3.HFT.Small
