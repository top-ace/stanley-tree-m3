module
public import StanleyM3.Many.Circle

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y : Fin m → ℚ} {s : Fin m → Fin m → ℚ} {A B : ℚ}
variable (p : Chords x y s A B)
variable {K : Type} [Field K] [CharZero K] {t : K}

def turn (s : Fin m → Fin m → ℚ) (t : K) (i j : Fin m) : K :=
  if i=j then 1 else ((s i j:K)+t)/((s i j:K)-t)
include p

theorem Chords.turn_power (ht : t^2=A) (i j : Fin m) : turn s t i j ^ m = 1 := by
  by_cases h : i=j
  · rw [turn,ite_eq_left h,one_pow]
  rw [turn,ite_eq_right h,div_pow,p.turn_pow ht h,div_self (pow_ne_zero _ (p.shift_ne ht h))]

theorem Chords.turn_one (ht : t^2=A) : turn s t i j = 1 ↔ i=j := by
  by_cases h : i=j
  · simp [turn,h]
  rw [turn,ite_eq_right h,div_eq_one_iff_eq (p.shift_ne ht h)]
  exact iff_of_false (fun he => p.sqrt_ne ht (by linear_combination he/2)) h

theorem Chords.turn_inj (ht : t^2=A) (i : Fin m) : Function.Injective (turn s t i) := by
  intro j l he
  by_cases hj : i=j
  · exact hj.symm.trans ((p.turn_one ht).mp (he.symm.trans ((p.turn_one ht).mpr hj)))
  by_cases hl : i=l
  · exact ((p.turn_one ht).mp (he.trans ((p.turn_one ht).mpr hl))).symm.trans hl
  rw [turn,turn,ite_eq_right hj,ite_eq_right hl,
    div_eq_div_iff (p.shift_ne ht hj) (p.shift_ne ht hl)] at he
  apply p.distinct hj hl
  apply Rat.cast_injective (α:=K)
  apply mul_left_cancel₀ (p.sqrt_ne ht)
  linear_combination -he/2

theorem Chords.turn_onto (ht : t^2=A) (i : Fin m) {ζ : K} (hz : ζ^m=1) :
    ∃ j, turn s t i j = ζ := by
  have hm : 0 < m := by have := p.size; omega
  have he : univ.image (turn s t i) = nthRootsFinset m 1 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact (mem_nthRootsFinset hm _).mpr (p.turn_power ht i j)
    rw [card_image_of_injective _ (p.turn_inj ht i),card_univ,Fintype.card_fin,nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have hmζ := (mem_nthRootsFinset hm _).mpr hz
  rw [← he] at hmζ
  obtain ⟨j,_,h⟩ := mem_image.mp hmζ
  exact ⟨j,h⟩

end StanleyM3.Many
