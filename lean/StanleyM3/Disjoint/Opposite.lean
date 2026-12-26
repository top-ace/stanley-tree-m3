module
public import StanleyM3.Disjoint.Direction

/-! Lifting opposite sums. A sum of two opposite chords is parallel
to two distinct reduced directions. Its first n coefficients therefore
vanish, in both coordinates at once. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
open Polynomial
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}

theorem det_cancel {a b c : ℚ[X]} (ha : a.coeff 0 ≠ 0)
    (hd : X^n ∣ a*(b-c)) : Close n b c :=
  Close.cancel (A:=a) (by rw [Close,← mul_sub];exact hd) ha

theorem independent {v u : Path2} (hd : det (coord u 0) (coord v 0) ≠ 0)
    (hu : X^n ∣ wedge u (y₀-x₀)) (hv : X^n ∣ wedge v (y₀-x₀)) : Near n x₀ y₀ := by
  have he : (wedge u v).coeff 0 ≠ 0 := by rwa [wedge_zero]
  have hh (b c : ℚ[X]) :
      X^n ∣ b*wedge u (y₀-x₀) - c*wedge v (y₀-x₀) :=
    dvd_sub (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
  have h₁ : Close n y₀.1 x₀.1 := by
    apply det_cancel he
    convert hh v.1 u.1 using 1
    simp [wedge];ring
  have h₂ : Close n y₀.2 x₀.2 := by
    apply det_cancel he
    convert hh v.2 u.2 using 1
    simp [wedge];ring
  intro i hi
  exact Prod.ext (h₁.symm.coeff hi) (h₂.symm.coeff hi)

def Diam (n : ℕ) (A B : Fin m → Path2) :=
  ∃ p q : Fin m → Fin m, ∀ i j, Near n (A i+A (p i)) (B j+B (q j))

namespace Frame
variable (g : Frame m N l A₀ B₀ δ)
include g

theorem parallel_sum {c : ℚ} {p q : Fin m} (hn : N=l+n)
    (h : Config (ground A₀) (ground B₀) (diff A₀ B₀ δ) c)
    (hi : normed (ground A₀) p = -normed (ground A₀) i)
    (hj : normed (ground B₀) q = -normed (ground B₀) j) :
    X^n ∣ wedge (red A₀ B₀ δ i j) ((B₀ j+B₀ q)-(A₀ i+A₀ p)) := by
  rw [add_sub_add_comm,wedge_add]
  exact dvd_add (g.cross_project h.clean hn (det_self _))
    (g.cross_project h.clean hn (h.opposite_parallel hi hj))

theorem lift {c : ℚ} (hn : N=l+n)
    (h : Config (ground A₀) (ground B₀) (diff A₀ B₀ δ) c) :
    Diam n A₀ B₀ := by
  obtain ⟨h₁,h₂⟩ := h.opposite
  choose p hp using h₁
  choose q hq using h₂
  refine ⟨p,q,fun i j => ?_⟩
  have he : normed (ground A₀) i = -normed (ground A₀) (p i) := by rw [hp,neg_neg]
  have hx := g.parallel_sum hn h (hp i) (hq j)
  have hy := g.parallel_sum hn h he (hq j)
  rw [add_comm (A₀ (p i))] at hy
  refine independent ?_ hx hy
  rw [red_zero,red_zero]
  exact h.col j i (p i) (h.opposite_neq (hp i))

/-- Plane version of directionslift, with arbitrary finite cost
precision n after the row contacts. No numbering of the vertices
or extension by roots of unity is required. -/
theorem directionslift (hn : N=l+n) : Diam n A₀ B₀ := by
  obtain ⟨π,c,hc⟩ := g.rigid
  obtain ⟨p,q,he⟩ := (g.perm π).lift hn hc
  refine ⟨p,fun j => π (q (π.symm j)),fun i j => ?_⟩
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using he i (π.symm j)

end Frame
end StanleyM3.Disjoint.Plot
