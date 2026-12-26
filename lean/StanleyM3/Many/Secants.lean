module
public import StanleyM3.Many.Chords

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y : Fin m → ℚ} {s : Fin m → Fin m → ℚ} {A B : ℚ}
variable (p : Chords x y s A B)
include p

theorem Chords.separate (h : i ≠ j) (hx : x i=x j) : y i ≠ y j := by
  intro hy
  have h₁ := p.chord h
  have h₂ := p.dual h
  rw [← hx,← hy,sub_self,mul_zero] at h₁ h₂
  have hz : y i=0 := by linarith
  obtain ⟨l,hl⟩ := p.live
  have hil : i ≠ l := fun e => hl (e ▸ hz)
  have h₃ := p.chord hil
  have h₄ := p.dual hil
  have hh : (s i l^2-A)*(x i-x l)=0 := by
    linear_combination s i l*h₃ - h₄ + h₂ + 2*s i l*hz
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (p.den hil)))
  rw [he,sub_self,mul_zero] at h₃
  exact hl (by linarith)

theorem Chords.distinct (hj : i ≠ j) (hl : i ≠ l) (he : s i j=s i l) : j=l := by
  have h₁ := p.chord hj
  have h₂ := p.dual hj
  rw [he] at h₁ h₂
  have hh : (s i l^2-A)*(x l-x j)=0 := by
    linear_combination s i l*(h₁-p.chord hl) - (h₂-p.dual hl)
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (p.den hl)))
  rw [← hx,p.chord hl] at h₁
  exact Classical.byContradiction fun h => p.separate h hx.symm (add_left_cancel h₁.symm)

theorem Chords.transport (h : i ≠ j) (l : Fin m) :
    ∃! t, l ≠ t ∧ s l t = s i j := by
  obtain ⟨t,ht,he⟩ := p.shift h l
  exact ⟨t,⟨ht,he⟩,fun a h₀ => p.distinct h₀.1 ht (h₀.2.trans he.symm)⟩


theorem Chords.permutation (h : i ≠ j) :
    ∃ e : Equiv.Perm (Fin m), ∀ l, l ≠ e l ∧ s l (e l)=s i j := by
  choose f hf hg using p.shift h
  have hh : Function.Injective f := by
    intro l t he
    have h' := p.neg (hf l)
    rw [hg,he] at h'
    exact p.distinct (by rw [← he]; exact (hf l).symm) (hf t).symm
      (by rw [h',p.neg (hf t),hg])
  exact ⟨Equiv.ofBijective f ⟨hh,Finite.injective_iff_surjective.mp hh⟩,fun l => ⟨hf l,hg l⟩⟩

end StanleyM3.Many
