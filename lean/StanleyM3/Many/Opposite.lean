module
public import StanleyM3.Many.Turn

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
include p


theorem Chords.degree (ht : t^2=A) {ζ : K} (hz : IsPrimitiveRoot ζ m) :
    (minpoly ℚ ζ).natDegree ≤ 2 := by
  have hm := p.size
  let i : Fin m := ⟨0,by omega⟩
  obtain ⟨j,hj⟩ := p.turn_onto ht i hz.pow_eq_one
  have h : i ≠ j := fun he => hz.ne_one (by omega) (hj.symm.trans ((p.turn_one ht).mpr he))
  let a := s i j ^ 2 - A
  let c := -2 * (s i j ^ 2 + A)
  let P : ℚ[X] := C a * X^2 + C c * X + C a
  have hp : P.natDegree = 2 := natDegree_quadratic (sub_ne_zero.mpr (p.den h))
  have h₁ : ((s i j:K)-t)*ζ=(s i j:K)+t := by
    rw [← hj,turn,ite_eq_right h,mul_div_cancel₀ _ (p.shift_ne ht h)]
  have h₂ : aeval ζ P = 0 := by
    simp only [P,a,c,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat,aeval_C,aeval_X]
    have h₃ : t^2=algebraMap ℚ K A := ht
    rw [← h₃,show algebraMap ℚ K (s i j) = (s i j:K) from rfl]
    linear_combination (((s i j:K)+t)*ζ - ((s i j:K)-t))*h₁
  have hne := ne_zero_of_natDegree_gt (show 0 < P.natDegree by rw [hp];omega)
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ ζ h₂) hne).trans hp.le

theorem Chords.classify : m=4 ∨ m=6 := by
  have hm := p.size
  let : NeZero m := ⟨by omega⟩
  let F := AlgebraicClosure ℚ
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F m
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (A:F) zero_lt_two
  have hp := p.degree ht hζ
  rw [← hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (by omega)),
    natDegree_cyclotomic] at hp
  exact (Moments.small_totient (by omega) hp).resolve_left (by omega)

theorem Chords.opposite (i : Fin m) : ∃ j, i ≠ j ∧ s i j = 0 := by
  let F := AlgebraicClosure ℚ
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (A:F) zero_lt_two
  have hv : Even m := by rcases p.classify with rfl|rfl <;> decide
  obtain ⟨j,hj⟩ := p.turn_onto ht i (hv.neg_one_pow (α:=F))
  have h : i ≠ j := by
    intro he
    rw [(p.turn_one ht).mpr he] at hj
    norm_num at hj
  refine ⟨j,h,?_⟩
  rw [turn,ite_eq_right h,div_eq_iff (p.shift_ne ht h)] at hj
  have he : (s i j:F)=0 := by linear_combination hj/2
  exact_mod_cast he

end StanleyM3.Many
