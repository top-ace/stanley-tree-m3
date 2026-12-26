module
public import StanleyM3.Interpolation.Residues

@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {F : Type*} [Field F]
variable {x d : Fin m → PowerSeries F} {H P Q : (PowerSeries F)[X]} {a : F}
variable {Δ f : ℕ} {z : PowerSeries F}

/-- The reduced square interpolant and the third moment tests. -/
def Cubic (x d : Fin m → PowerSeries F) (Δ n : ℕ) : Prop :=
  ∀ l : ℕ, l+3<m → t F^(Δ+n) ∣ ∑ i,d i^3*x i^l

variable (h : Residues x d H z Δ n)
include h

theorem Residues.square_test (hc : Cubic x d Δ n) (hp : P.natDegree < m)
    (he : ∀ i, P.eval (x i) = t F^f*d i^2) : (P.map (jet F n)).natDegree ≤ 2 := by
  apply h.triangular hp
  intro l hl
  have hh : ∑ i, d i * (P*X^l).eval (x i) = t F^f * ∑ i,d i^3*x i^l := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [eval_mul,he,eval_pow,eval_X]
    ring
  rw [hh]
  exact dvd_mul_of_dvd_right (hc _ (by omega)) _

theorem Residues.square_degree (hc : Cubic x d Δ n) (hp : P.natDegree < m)
    (he : ∀ i, P.eval (x i) = t F^f*d i^2) : (P.map (red F)).natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  rw [coeff_map]
  have hz := h.reduce_constant (y:=P.coeff l) (v:=0) (by
    rw [map_zero,← coeff_map]
    exact coeff_eq_zero_of_natDegree_lt ((h.square_test hc hp he).trans_lt hl))
  exact hz.trans (map_zero _)

theorem Residues.square_exists :
    ∃ (f : ℕ) (P : (PowerSeries F)[X]), P.natDegree < m ∧
      (∀ i, P.eval (x i) = t F^f*d i^2) ∧ (0<f → P.map (red F) ≠ 0) := by
  let y := fun i => inc F (x i)
  let b := fun i => inc F (d i^2)
  have hy : Set.InjOn y ↑(univ : Finset (Fin m)) := (inc_injective.comp h.distinct).injOn
  let L := Lagrange.interpolate univ y b
  obtain ⟨f,P,hP,hD,hred⟩ := minimally_clear L
  refine ⟨f,P,?_,fun i => ?_,hred⟩
  · rw [hD]
    by_cases hh : L=0
    · rw [hh,natDegree_zero]; have := h.size;omega
    have hl := Lagrange.degree_interpolate_lt b hy
    rw [card_univ,Fintype.card_fin] at hl
    exact (natDegree_lt_iff_degree_lt hh).mpr hl
  apply inc_injective
  have hL : L.eval (y i) = b i := Lagrange.eval_interpolate_at_node b hy (mem_univ _)
  rw [← eval_map_apply,hP,eval_mul,eval_C,map_mul,map_pow]
  exact congrArg (_ * ·) hL


theorem Residues.square_dvd (he : ∀ i, P.eval (x i) = t F^f*d i^2) :
    nodes x ∣ P*(derivative (nodes x))^2-C (t F^f*(t F^Δ)^2)*H^2 := by
  apply nodes_dvd h.distinct
  intro i
  have hd := eval_row x d i
  rw [h.row_eq,eval_mul,eval_C] at hd
  rw [eval_sub,eval_mul,eval_pow,he,eval_mul,eval_C,eval_pow]
  linear_combination -t F^f * (t F^Δ*H.eval (x i)+d i*(derivative (nodes x)).eval (x i)) * hd

end StanleyM3.Interpolation
