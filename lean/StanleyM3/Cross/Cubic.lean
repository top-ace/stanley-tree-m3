module
public import StanleyM3.Cross.CubicOrder

/-! Three bounds by centering the ordinary product on a single row. The second bound needs just one top derivative. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {n d r i j t k σ q : ℕ} {A B C' D : Series}
variable {Y Z L M U V W F G : TripleSeries}

structure Cubic (k σ q j : ℕ) (U V Y Z : TripleSeries) : Prop where
  room : σ+k<j
  budget : j ≤ q
  unit : (Y 0).coeff 0=1
  nearby : Low3 k (center3 Y (Y 0))
  opposite : Low3 k (center3 Z (Y 0))
  pairs : Low3 q (Y-Z)
  low : Low3 σ (U-V)
  high : ∀ i,((U-V) i).natDegree≤j
  basic : X^(σ+2*k) ∣ singleRow U Y-singleRow V Z
  derived : X^(j+1) ∣ pairRow U Y-pairRow V Z

variable (h : Cubic k σ q j U V Y Z)
include h

theorem Cubic.centered :
    X^(σ+2*k) ∣ singleRow U (center3 Y (Y 0))-singleRow V (center3 Z (Y 0)) := by
  apply triple_error h.low h.nearby h.opposite
  rw [center_sub]
  exact h.pairs.mono (h.room.le.trans h.budget)

theorem Cubic.total : X^(σ+2*k) ∣ ∑ i,(U-V) i := by
  let n := min (σ+2*k) (j+1)
  have hh : X^n ∣ ∑ i,(U-V) i := by
    apply unit_cancel (show ((Y 0)^2).coeff 0=1 by rw [sq,Obstruction.mul_0,h.unit,one_mul])
    rw [single_observe]
    exact dvd_add (dvd_sub (mono_dvd h.centered (min_le_left ..))
      (mono_dvd h.basic (min_le_left ..))) (dvd_mul_of_dvd_right
        (mono_dvd h.derived (min_le_right ..)) _)
  by_cases hi : σ+2*k ≤ j+1
  · exact mono_dvd hh (le_min le_rfl hi)
  rw [low_degree hh ((vec_degree h.high).trans_lt (by unfold n;omega))]
  exact dvd_zero _

theorem Cubic.linear : X^(σ+2*k) ∣ pairRow U Y-pairRow V Z := by
  apply unit_cancel h.unit
  apply (dvd_add_left (dvd_sub h.centered h.basic)).mp
  rw [add_comm (Y 0*_ : Series),← single_observe]
  exact dvd_mul_of_dvd_right h.total _

theorem Cubic.mean : X^(min (σ+2*k) q) ∣ dot3 (U-V) Y := by
  apply dot_pair (mono_dvd h.total (min_le_left ..))
  have hv := h.linear
  rw [pair_sub_both] at hv
  apply (dvd_add_left _).mp (mono_dvd hv (min_le_left _ q))
  exact mono_dvd (pair_low (low3_zero V) h.pairs) (by omega)

theorem Cubic.mark (hr : r≤k) (hf : Low3 r (center3 F (F 0)))
    (hh : X^(σ+k+r) ∣ mixedRow U F Y-mixedRow V F Z) :
    X^(σ+k+r) ∣ dot3 (U-V) F := by
  have h₀ := mono_dvd h.total (show σ+k+r≤σ+2*k by omega)
  apply dot_pair h₀
  apply unit_cancel h.unit
  rw [mixed_observe U V F Y Z (Y 0) (F 0)]
  apply dvd_sub
  · exact dvd_add (dvd_sub hh (dvd_mul_of_dvd_right (mono_dvd h.linear (by omega)) _))
      (dvd_mul_of_dvd_right h₀ _)
  exact mixed_error h.low h.nearby hf (by
    rw [center_sub]
    exact h.pairs.mono (h.room.le.trans h.budget))

end StanleyM3.Cross
