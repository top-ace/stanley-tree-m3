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

def l7 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) * X ^ 1 + C (z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 2 + C (2 * z 3 0 (by decide)) * X ^ 3 + C (1) * X ^ 4
def f7_1 : Polynomial (Low 3) := C (z 3 0 (by decide)) + C (1) * X ^ 1
def f7_2 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) + C (z 3 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
def f7_3 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (2 * z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
def f7_4 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 1 + C (z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
def f7_5 : Polynomial (Low 3) := C (-2 * z 3 0 (by decide) * z 3 1 (by decide) + -1 * z 3 2 (by decide)) + C (2 * z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (z 3 0 (by decide)) * X ^ 2
def f7_6 : Polynomial (Low 3) := C (-1 * z 3 0 (by decide) * z 3 2 (by decide) + z 3 1 (by decide) * z 3 1 (by decide)) + C (-1 * z 3 0 (by decide) * z 3 1 (by decide) + -1 * z 3 2 (by decide)) * X ^ 1 + C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 2
def f7_8 : Polynomial (Low 3) := C (-1 * z 3 0 (by decide) * z 3 2 (by decide) + z 3 1 (by decide) * z 3 1 (by decide)) + C (z 3 1 (by decide)) * X ^ 2 + C (-1 * z 3 0 (by decide)) * X ^ 3
def b7 : Polynomial (Low 3) := f7_1 * f7_2 * f7_3 * f7_4 * f7_5 * f7_6 * f7_8

theorem core7 : l7.map (inc 3) = t7.L := by
  rw [L7]
  simp (config := {decide := true}) only [l7,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

theorem monic7 : l7.Monic :=
  monic_of_injective (inc_injective 3) (by rw [core7]; exact L_monic _)

theorem deg7 : l7.natDegree = 4 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 3),core7,L_degree,order7]

theorem partners7 (y : RTree) (hy : y.order ≤ 4) (hne : y ≠ t7) :
    Supplies t7.D y.D (b7.map (inc 3)) := by
  rcases class4 y hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hv : (f7_1.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _
    left
    have e : t1.D = f7_1.map (inc 3) := by
      rw [D1]
      simp (config := {decide := true}) only [f7_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f7_2.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
    left
    have e : t2.D = f7_2.map (inc 3) := by
      rw [D2]
      simp (config := {decide := true}) only [f7_2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f7_3.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    left
    have e : t3.D = f7_3.map (inc 3) := by
      rw [D3]
      simp (config := {decide := true}) only [f7_3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f7_4.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    left
    have e : t4.D = f7_4.map (inc 3) := by
      rw [D4]
      simp (config := {decide := true}) only [f7_4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f7_5.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    refine Or.inr ⟨_,1,?_,hv⟩
    rw [D5,D7]
    simp (config := {decide := true}) only [f7_5,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · have hv : (f7_6.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D6,D7]
    simp (config := {decide := true}) only [f7_6,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · exact (hne rfl).elim
  · have hv : (f7_8.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_left _ _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D8,D7]
    simp (config := {decide := true}) only [f7_8,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring

theorem bound7 : (derivative l7 * b7).natDegree ≤ 19 := by
  have ha : b7.natDegree ≤ 16 := by
    unfold b7 f7_1 f7_2 f7_3 f7_4 f7_5 f7_6 f7_8
    compute_degree!
  have hb := natDegree_derivative_le l7
  rw [deg7] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

def c7 : F[X] := C (39) * X ^ 1 + C (4) * X ^ 2 + C (4) * X ^ 3 + C (1) * X ^ 4
def h7_0 : F[X] := C (88) * X ^ 0 + C (66) * X ^ 1 + C (66) * X ^ 2 + C (67) * X ^ 3
def h7_1 : F[X] := C (69) * X ^ 0 + C (6) * X ^ 1 + C (38) * X ^ 2 + C (85) * X ^ 3
def h7_2 : F[X] := C (59) * X ^ 0 + C (65) * X ^ 1 + C (97) * X ^ 2 + C (32) * X ^ 3
def h7_3 : F[X] := C (98) * X ^ 0 + C (70) * X ^ 1 + C (11) * X ^ 2 + C (31) * X ^ 3
def h7_4 : F[X] := C (77) * X ^ 0 + C (24) * X ^ 1 + C (47) * X ^ 2 + C (58) * X ^ 3

theorem specL7 : l7.map (sample 3) = c7 := by
  simp (config := {decide := true}) only [l7,c7,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

theorem specB7 : (derivative l7 * b7).map (sample 3) = h7_0 + c7 * (h7_1 + c7 * (h7_2 + c7 * (h7_3 + c7 * (h7_4)))) := by
  rw [Polynomial.map_mul, ← derivative_map, specL7]
  calc
    _ = (h7_0 + c7 * (h7_1 + c7 * (h7_2 + c7 * (h7_3 + c7 * (h7_4))))) + 101 * (-2949506 + 17689278 * X + 4649967 * X ^ 2 + 36997228 * X ^ 3 + 5517967 * X ^ 4 + 1035999 * X ^ 5 + -1320917 * X ^ 6 + -6027227 * X ^ 7 + -2346652 * X ^ 8 + -1256604 * X ^ 9 + -494684 * X ^ 10 + -132321 * X ^ 11 + -59200 * X ^ 12 + -18789 * X ^ 13 + -6947 * X ^ 14 + -2637 * X ^ 15 + -625 * X ^ 16 + -144 * X ^ 17 + -27 * X ^ 18 + -2 * X ^ 19) := by
      simp (config := {decide := true}) only [b7,f7_1,f7_2,f7_3,f7_4,f7_5,f7_6,f7_8,c7,h7_0,h7_1,h7_2,h7_3,h7_4,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

theorem degree_preserved7 :
    (derivative l7 * b7).natDegree = 19 ∧
    ((derivative l7 * b7).map (sample 3)).natDegree = 19 := by
  have h : ((derivative l7 * b7).map (sample 3)).coeff 19 = 58 := by
    have e : (derivative l7 * b7).map (sample 3) = C (88) * X ^ 0 + C (30) * X ^ 1 + C (21) * X ^ 2 + C (48) * X ^ 3 + C (90) * X ^ 4 + C (36) * X ^ 5 + C (65) * X ^ 6 + C (80) * X ^ 7 + C (75) * X ^ 8 + C (31) * X ^ 9 + C (18) * X ^ 10 + C (59) * X ^ 11 + C (18) * X ^ 12 + C (62) * X ^ 13 + C (14) * X ^ 14 + C (37) * X ^ 15 + C (54) * X ^ 16 + C (66) * X ^ 18 + C (58) * X ^ 19 := by
      rw [specB7]
      calc
        (h7_0 + c7 * (h7_1 + c7 * (h7_2 + c7 * (h7_3 + c7 * (h7_4))))) = (C (88) * X ^ 0 + C (30) * X ^ 1 + C (21) * X ^ 2 + C (48) * X ^ 3 + C (90) * X ^ 4 + C (36) * X ^ 5 + C (65) * X ^ 6 + C (80) * X ^ 7 + C (75) * X ^ 8 + C (31) * X ^ 9 + C (18) * X ^ 10 + C (59) * X ^ 11 + C (18) * X ^ 12 + C (62) * X ^ 13 + C (14) * X ^ 14 + C (37) * X ^ 15 + C (54) * X ^ 16 + C (66) * X ^ 18 + C (58) * X ^ 19) + 101 * (27 * X + 894 * X ^ 2 + 58736 * X ^ 3 + 1824422 * X ^ 4 + 1313001 * X ^ 5 + 2179741 * X ^ 6 + 2458279 * X ^ 7 + 1383169 * X ^ 8 + 1028041 * X ^ 9 + 480815 * X ^ 10 + 212468 * X ^ 11 + 85741 * X ^ 12 + 26984 * X ^ 13 + 8029 * X ^ 14 + 2038 * X ^ 15 + 403 * X ^ 16 + 72 * X ^ 17 + 9 * X ^ 18) := by
          simp (config := {decide := true}) only [c7,h7_0,h7_1,h7_2,h7_3,h7_4,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 3) (p := derivative l7 * b7)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound7) (h.symm ▸ (by decide : (58 : F) ≠ 0))
  exact ⟨le_antisymm bound7 (hb.ge.trans ha),hb⟩

theorem columns7 :
    column c7 (h7_0 + c7 * (h7_1 + c7 * (h7_2 + c7 * (h7_3 + c7 * (h7_4))))) 0 = left7 ∧
    column c7 (h7_0 + c7 * (h7_1 + c7 * (h7_2 + c7 * (h7_3 + c7 * (h7_4))))) 1 = right7 := by
  have hm : c7.Monic := specL7 ▸ monic7.map _
  have hd : c7.natDegree = 4 := by rw [← specL7,monic7.natDegree_map,deg7]
  have h0 : h7_0.natDegree < c7.natDegree := by rw [hd]; unfold h7_0; compute_degree!
  have h1 : h7_1.natDegree < c7.natDegree := by rw [hd]; unfold h7_1; compute_degree!
  have h2 : h7_2.natDegree < c7.natDegree := by rw [hd]; unfold h7_2; compute_degree!
  have h3 : h7_3.natDegree < c7.natDegree := by rw [hd]; unfold h7_3; compute_degree!
  have h4 : h7_4.natDegree < c7.natDegree := by rw [hd]; unfold h7_4; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1,column_low hm h2,column_low hm h3,column_low hm h4]
  simp (config := {decide := true}) only [h7_0,h7_1,h7_2,h7_3,h7_4,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left7,right7]
  all_goals constructor <;> ring

theorem row7 : Row t7 3 l7 b7 4 0 1 := by
  refine ⟨order7,core7,monic7,deg7,partners7,bound7.trans_lt (by decide),?_,?_⟩
  · rw [specL7,specB7,columns7.1]
    have e : left7 = C (88) * X ^ 0 + C (69) * X ^ 1 + C (59) * X ^ 2 + C (98) * X ^ 3 + C (77) * X ^ 4 := by simp (config := {decide := true}) only [left7,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL7,specB7,columns7.1,columns7.2]
    exact coprime7

end StanleyM3.HFT.Small
