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

def l3 : Polynomial (Low 2) := C (z 2 0 (by decide) * z 2 0 (by decide)) * X ^ 1 + C (2 * z 2 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
def f3_1 : Polynomial (Low 2) := C (z 2 0 (by decide)) + C (1) * X ^ 1
def f3_2 : Polynomial (Low 2) := C (z 2 0 (by decide) * z 2 0 (by decide) + z 2 1 (by decide)) + C (z 2 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
def f3_4 : Polynomial (Low 2) := C (z 2 1 (by decide)) + C (-1 * z 2 0 (by decide)) * X ^ 1
def b3 : Polynomial (Low 2) := f3_1 * f3_2 * f3_4

theorem core3 : l3.map (inc 2) = t3.L := by
  rw [L3]
  simp (config := {decide := true}) only [l3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

theorem monic3 : l3.Monic :=
  monic_of_injective (inc_injective 2) (by rw [core3]; exact L_monic _)

theorem deg3 : l3.natDegree = 3 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 2),core3,L_degree,order3]

theorem partners3 (y : RTree) (hy : y.order ≤ 3) (hne : y ≠ t3) :
    Supplies t3.D y.D (b3.map (inc 2)) := by
  rcases class3 y hy with rfl|rfl|rfl|rfl
  · have hv : (f3_1.map (inc 2)) ∣ b3.map (inc 2) := by
      unfold b3
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
    left
    have e : t1.D = f3_1.map (inc 2) := by
      rw [D1]
      simp (config := {decide := true}) only [f3_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f3_2.map (inc 2)) ∣ b3.map (inc 2) := by
      unfold b3
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    left
    have e : t2.D = f3_2.map (inc 2) := by
      rw [D2]
      simp (config := {decide := true}) only [f3_2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · exact (hne rfl).elim
  · have hv : (f3_4.map (inc 2)) ∣ b3.map (inc 2) := by
      unfold b3
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_left _ _
    refine Or.inr ⟨_,1,?_,hv⟩
    rw [D4,D3]
    simp (config := {decide := true}) only [f3_4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring

theorem bound3 : (derivative l3 * b3).natDegree ≤ 6 := by
  have ha : b3.natDegree ≤ 4 := by
    unfold b3 f3_1 f3_2 f3_4
    compute_degree!
  have hb := natDegree_derivative_le l3
  rw [deg3] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

def c3 : F[X] := C (4) * X ^ 1 + C (4) * X ^ 2 + C (1) * X ^ 3
def h3_0 : F[X] := C (57) * X ^ 0 + C (57) * X ^ 1 + C (90) * X ^ 2
def h3_1 : F[X] := C (18) * X ^ 0 + C (2) * X ^ 1 + C (23) * X ^ 2
def h3_2 : F[X] := C (95) * X ^ 0

theorem specL3 : l3.map (sample 2) = c3 := by
  simp (config := {decide := true}) only [l3,c3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

theorem specB3 : (derivative l3 * b3).map (sample 2) = h3_0 + c3 * (h3_1 + c3 * (h3_2)) := by
  rw [Polynomial.map_mul, ← derivative_map, specL3]
  calc
    _ = (h3_0 + c3 * (h3_1 + c3 * (h3_2))) + 101 * (3 + 7 * X + -12 * X ^ 2 + -31 * X ^ 3 + -24 * X ^ 4 + -8 * X ^ 5 + -1 * X ^ 6) := by
      simp (config := {decide := true}) only [b3,f3_1,f3_2,f3_4,c3,h3_0,h3_1,h3_2,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

theorem degree_preserved3 :
    (derivative l3 * b3).natDegree = 6 ∧
    ((derivative l3 * b3).map (sample 2)).natDegree = 6 := by
  have h : ((derivative l3 * b3).map (sample 2)).coeff 6 = 95 := by
    have e : (derivative l3 * b3).map (sample 2) = C (57) * X ^ 0 + C (28) * X ^ 1 + C (74) * X ^ 2 + C (27) * X ^ 3 + C (51) * X ^ 4 + C (76) * X ^ 5 + C (95) * X ^ 6 := by
      rw [specB3]
      calc
        (h3_0 + c3 * (h3_1 + c3 * (h3_2))) = (C (57) * X ^ 0 + C (28) * X ^ 1 + C (74) * X ^ 2 + C (27) * X ^ 3 + C (51) * X ^ 4 + C (76) * X ^ 5 + C (95) * X ^ 6) + 101 * (X + 16 * X ^ 2 + 31 * X ^ 3 + 23 * X ^ 4 + 7 * X ^ 5) := by
          simp (config := {decide := true}) only [c3,h3_0,h3_1,h3_2,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 2) (p := derivative l3 * b3)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound3) (h.symm ▸ (by decide : (95 : F) ≠ 0))
  exact ⟨le_antisymm bound3 (hb.ge.trans ha),hb⟩

theorem columns3 :
    column c3 (h3_0 + c3 * (h3_1 + c3 * (h3_2))) 0 = left3 ∧
    column c3 (h3_0 + c3 * (h3_1 + c3 * (h3_2))) 1 = right3 := by
  have hm : c3.Monic := specL3 ▸ monic3.map _
  have hd : c3.natDegree = 3 := by rw [← specL3,monic3.natDegree_map,deg3]
  have h0 : h3_0.natDegree < c3.natDegree := by rw [hd]; unfold h3_0; compute_degree!
  have h1 : h3_1.natDegree < c3.natDegree := by rw [hd]; unfold h3_1; compute_degree!
  have h2 : h3_2.natDegree < c3.natDegree := by rw [hd]; unfold h3_2; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1,column_low hm h2]
  simp (config := {decide := true}) only [h3_0,h3_1,h3_2,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left3,right3]
  all_goals constructor <;> ring

theorem row3 : Row t3 2 l3 b3 2 0 1 := by
  refine ⟨order3,core3,monic3,deg3,partners3,bound3.trans_lt (by decide),?_,?_⟩
  · rw [specL3,specB3,columns3.1]
    have e : left3 = C (57) * X ^ 0 + C (18) * X ^ 1 + C (95) * X ^ 2 := by simp (config := {decide := true}) only [left3,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL3,specB3,columns3.1,columns3.2]
    exact coprime3

end StanleyM3.HFT.Small
