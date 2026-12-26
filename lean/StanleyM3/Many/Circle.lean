module
public import StanleyM3.Many.Secants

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
def ray (x y : Fin m → ℚ) (B : ℚ) (t : K) (i : Fin m) : K :=
  2*t^2*x i+B+2*t*y i
include p


theorem Chords.sqrt_ne (ht : t^2=A) : t ≠ 0 := by
  rintro rfl
  exact p.nondegenerate (by exact_mod_cast (show (A:K)=0 by rw [← ht];ring))

theorem Chords.shift_ne (ht : t^2=A) (h : i ≠ j) : (s i j:K)-t ≠ 0 := by
  intro he
  exact p.den h (by exact_mod_cast (show (s i j:K)^2 = A by rw [sub_eq_zero.mp he,ht]))

theorem Chords.rotate (ht : t^2=A) (h : i ≠ j) :
    ((s i j:K)-t) * ray x y B t i = ((s i j:K)+t) * ray x y B t j := by
  have hx : (s i j:K)*(x i-x j)=y i+y j := by exact_mod_cast p.chord h
  have hy : (s i j:K)*(y i-y j)=A*((x i:K)+x j)+B := by exact_mod_cast p.dual h
  unfold ray
  linear_combination 2*t^2*hx + 2*t*hy - 2*t*(x i+x j)*ht

theorem Chords.turn_pow_helper (ht : t^2=A) (h : i ≠ j)
    (hu : ∃ l, ray x y B t l ≠ 0) : ((s i j:K)+t)^m=((s i j:K)-t)^m := by
  obtain ⟨b,hb⟩ := hu
  have hn : ∀ l, ray x y B t l ≠ 0 := by
    intro l hl
    by_cases e : b=l
    · exact hb (e.symm ▸ hl)
    have hh := p.rotate ht e
    rw [hl,mul_zero] at hh
    exact mul_ne_zero (p.shift_ne ht e) hb hh
  obtain ⟨e,he⟩ := p.permutation h
  have hv (l : Fin m) :
      ((s i j:K)+t) * ray x y B t (e l) = ((s i j:K)-t) * ray x y B t l := by
    rw [← (he l).2]
    exact (p.rotate ht (he l).1).symm
  have ho := prod_congr (s₁:=univ) rfl (fun l _ => hv l)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin,
    Equiv.prod_comp e (ray x y B t)] at ho
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun l _ => hn l) ho

theorem Chords.turn_pow (ht : t^2=A) (h : i ≠ j) :
    ((s i j:K)+t)^m=((s i j:K)-t)^m := by
  obtain ⟨l,hl⟩ := p.live
  by_cases hh : ray x y B t l = 0
  · have ht' : (-t)^2=A := (neg_sq t).trans ht
    have hv : ray x y B (-t) l ≠ 0 := by
      intro he
      unfold ray at he hh
      apply mul_ne_zero (p.sqrt_ne ht) (Rat.cast_ne_zero.mpr hl)
      linear_combination (hh-he)/4
    simpa only [sub_neg_eq_add,← sub_eq_add_neg] using (p.turn_pow_helper ht' h ⟨l,hv⟩).symm
  exact p.turn_pow_helper ht h ⟨l,hh⟩

end StanleyM3.Many
