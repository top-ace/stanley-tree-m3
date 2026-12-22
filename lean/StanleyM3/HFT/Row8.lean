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

def l8 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) * X ^ 1 + C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 2 + C (z 3 0 (by decide)) * X ^ 3 + C (1) * X ^ 4
def f8_1 : Polynomial (Low 3) := C (z 3 0 (by decide)) + C (1) * X ^ 1
def f8_2 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) + C (z 3 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
def f8_3 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (2 * z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
def f8_4 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 1 + C (z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
def f8_5 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 2 (by decide) + -1 * z 3 1 (by decide) * z 3 1 (by decide)) + C (-2 * z 3 0 (by decide) * z 3 1 (by decide) + -1 * z 3 2 (by decide)) * X ^ 1 + C (2 * z 3 0 (by decide) * z 3 0 (by decide) + -1 * z 3 1 (by decide)) * X ^ 2 + C (2 * z 3 0 (by decide)) * X ^ 3
def f8_6 : Polynomial (Low 3) := C (-1 * z 3 0 (by decide) * z 3 1 (by decide) + -1 * z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (z 3 0 (by decide)) * X ^ 2
def f8_7 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 2 (by decide) + -1 * z 3 1 (by decide) * z 3 1 (by decide)) + C (-1 * z 3 1 (by decide)) * X ^ 2 + C (z 3 0 (by decide)) * X ^ 3
def b8 : Polynomial (Low 3) := f8_1 * f8_2 * f8_3 * f8_4 * f8_5 * f8_6 * f8_7

theorem core8 : l8.map (inc 3) = t8.L := by
  rw [L8]
  simp (config := {decide := true}) only [l8,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

theorem monic8 : l8.Monic :=
  monic_of_injective (inc_injective 3) (by rw [core8]; exact L_monic _)

theorem deg8 : l8.natDegree = 4 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 3),core8,L_degree,order8]

theorem partners8 (y : RTree) (hy : y.order ≤ 4) (hne : y ≠ t8) :
    Supplies t8.D y.D (b8.map (inc 3)) := by
  rcases class4 y hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hv : (f8_1.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _
    left
    have e : t1.D = f8_1.map (inc 3) := by
      rw [D1]
      simp (config := {decide := true}) only [f8_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f8_2.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
    left
    have e : t2.D = f8_2.map (inc 3) := by
      rw [D2]
      simp (config := {decide := true}) only [f8_2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f8_3.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    left
    have e : t3.D = f8_3.map (inc 3) := by
      rw [D3]
      simp (config := {decide := true}) only [f8_3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f8_4.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    left
    have e : t4.D = f8_4.map (inc 3) := by
      rw [D4]
      simp (config := {decide := true}) only [f8_4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f8_5.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D5,D8]
    simp (config := {decide := true}) only [f8_5,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · have hv : (f8_6.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    refine Or.inr ⟨_,1,?_,hv⟩
    rw [D6,D8]
    simp (config := {decide := true}) only [f8_6,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · have hv : (f8_7.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_left _ _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D7,D8]
    simp (config := {decide := true}) only [f8_7,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · exact (hne rfl).elim

theorem bound8 : (derivative l8 * b8).natDegree ≤ 20 := by
  have ha : b8.natDegree ≤ 17 := by
    unfold b8 f8_1 f8_2 f8_3 f8_4 f8_5 f8_6 f8_7
    compute_degree!
  have hb := natDegree_derivative_le l8
  rw [deg8] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

def c8 : F[X] := C (39) * X ^ 1 + C (9) * X ^ 2 + C (2) * X ^ 3 + C (1) * X ^ 4
def h8_0 : F[X] := C (14) * X ^ 0 + C (11) * X ^ 1 + C (81) * X ^ 2 + C (91) * X ^ 3
def h8_1 : F[X] := C (2) * X ^ 0 + C (82) * X ^ 1 + C (23) * X ^ 2 + C (62) * X ^ 3
def h8_2 : F[X] := C (88) * X ^ 0 + C (17) * X ^ 1 + C (26) * X ^ 2 + C (44) * X ^ 3
def h8_3 : F[X] := C (28) * X ^ 0 + C (38) * X ^ 2 + C (8) * X ^ 3
def h8_4 : F[X] := C (23) * X ^ 0 + C (88) * X ^ 1 + C (23) * X ^ 2 + C (11) * X ^ 3
def h8_5 : F[X] := C (64) * X ^ 0

theorem specL8 : l8.map (sample 3) = c8 := by
  simp (config := {decide := true}) only [l8,c8,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

theorem specB8 : (derivative l8 * b8).map (sample 3) = h8_0 + c8 * (h8_1 + c8 * (h8_2 + c8 * (h8_3 + c8 * (h8_4 + c8 * (h8_5))))) := by
  rw [Polynomial.map_mul, ← derivative_map, specL8]
  calc
    _ = (h8_0 + c8 * (h8_1 + c8 * (h8_2 + c8 * (h8_3 + c8 * (h8_4 + c8 * (h8_5)))))) + 101 * (-1998052 + -23297188 * X + -30516297 * X ^ 2 + -51744313 * X ^ 3 + -35917049 * X ^ 4 + -66081247 * X ^ 5 + -67559825 * X ^ 6 + -43932715 * X ^ 7 + -26643487 * X ^ 8 + -13673191 * X ^ 9 + -5806190 * X ^ 10 + -2276629 * X ^ 11 + -767851 * X ^ 12 + -219621 * X ^ 13 + -56876 * X ^ 14 + -11874 * X ^ 15 + -1951 * X ^ 16 + -280 * X ^ 17 + -19 * X ^ 18 + X ^ 19) := by
      simp (config := {decide := true}) only [b8,f8_1,f8_2,f8_3,f8_4,f8_5,f8_6,f8_7,c8,h8_0,h8_1,h8_2,h8_3,h8_4,h8_5,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

theorem degree_preserved8 :
    (derivative l8 * b8).natDegree = 20 ∧
    ((derivative l8 * b8).map (sample 3)).natDegree = 20 := by
  have h : ((derivative l8 * b8).map (sample 3)).coeff 20 = 64 := by
    have e : (derivative l8 * b8).map (sample 3) = C (14) * X ^ 0 + C (89) * X ^ 1 + C (88) * X ^ 2 + C (66) * X ^ 3 + C (95) * X ^ 4 + C (1) * X ^ 5 + C (70) * X ^ 6 + C (17) * X ^ 7 + C (74) * X ^ 8 + C (24) * X ^ 9 + C (4) * X ^ 10 + C (58) * X ^ 11 + C (42) * X ^ 12 + C (47) * X ^ 13 + C (90) * X ^ 14 + C (6) * X ^ 15 + C (70) * X ^ 16 + C (61) * X ^ 17 + C (97) * X ^ 18 + C (45) * X ^ 19 + C (64) * X ^ 20 := by
      rw [specB8]
      calc
        (h8_0 + c8 * (h8_1 + c8 * (h8_2 + c8 * (h8_3 + c8 * (h8_4 + c8 * (h8_5)))))) = (C (14) * X ^ 0 + C (89) * X ^ 1 + C (88) * X ^ 2 + C (66) * X ^ 3 + C (95) * X ^ 4 + C (1) * X ^ 5 + C (70) * X ^ 6 + C (17) * X ^ 7 + C (74) * X ^ 8 + C (24) * X ^ 9 + C (4) * X ^ 10 + C (58) * X ^ 11 + C (42) * X ^ 12 + C (47) * X ^ 13 + C (90) * X ^ 14 + C (6) * X ^ 15 + C (70) * X ^ 16 + C (61) * X ^ 17 + C (97) * X ^ 18 + C (45) * X ^ 19 + C (64) * X ^ 20) + 101 * (1357 * X ^ 2 + 17329 * X ^ 3 + 538951 * X ^ 4 + 59702204 * X ^ 5 + 68654460 * X ^ 6 + 47067708 * X ^ 7 + 29058471 * X ^ 8 + 14321935 * X ^ 9 + 5875473 * X ^ 10 + 2218939 * X ^ 11 + 716528 * X ^ 12 + 202935 * X ^ 13 + 53214 * X ^ 14 + 11776 * X ^ 15 + 2301 * X ^ 16 + 411 * X ^ 17 + 54 * X ^ 18 + 6 * X ^ 19) := by
          simp (config := {decide := true}) only [c8,h8_0,h8_1,h8_2,h8_3,h8_4,h8_5,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 3) (p := derivative l8 * b8)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound8) (h.symm ▸ (by decide : (64 : F) ≠ 0))
  exact ⟨le_antisymm bound8 (hb.ge.trans ha),hb⟩

theorem columns8 :
    column c8 (h8_0 + c8 * (h8_1 + c8 * (h8_2 + c8 * (h8_3 + c8 * (h8_4 + c8 * (h8_5)))))) 0 = left8 ∧
    column c8 (h8_0 + c8 * (h8_1 + c8 * (h8_2 + c8 * (h8_3 + c8 * (h8_4 + c8 * (h8_5)))))) 1 = right8 := by
  have hm : c8.Monic := specL8 ▸ monic8.map _
  have hd : c8.natDegree = 4 := by rw [← specL8,monic8.natDegree_map,deg8]
  have h0 : h8_0.natDegree < c8.natDegree := by rw [hd]; unfold h8_0; compute_degree!
  have h1 : h8_1.natDegree < c8.natDegree := by rw [hd]; unfold h8_1; compute_degree!
  have h2 : h8_2.natDegree < c8.natDegree := by rw [hd]; unfold h8_2; compute_degree!
  have h3 : h8_3.natDegree < c8.natDegree := by rw [hd]; unfold h8_3; compute_degree!
  have h4 : h8_4.natDegree < c8.natDegree := by rw [hd]; unfold h8_4; compute_degree!
  have h5 : h8_5.natDegree < c8.natDegree := by rw [hd]; unfold h8_5; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1,column_low hm h2,column_low hm h3,column_low hm h4,column_low hm h5]
  simp (config := {decide := true}) only [h8_0,h8_1,h8_2,h8_3,h8_4,h8_5,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left8,right8]
  all_goals constructor <;> ring

theorem row8 : Row t8 3 l8 b8 5 0 1 := by
  refine ⟨order8,core8,monic8,deg8,partners8,bound8.trans_lt (by decide),?_,?_⟩
  · rw [specL8,specB8,columns8.1]
    have e : left8 = C (14) * X ^ 0 + C (2) * X ^ 1 + C (88) * X ^ 2 + C (28) * X ^ 3 + C (23) * X ^ 4 + C (64) * X ^ 5 := by simp (config := {decide := true}) only [left8,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL8,specB8,columns8.1,columns8.2]
    exact coprime8

end StanleyM3.HFT.Small
