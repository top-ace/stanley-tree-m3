module
public import StanleyM3.Three.RawWeights

/-! Two independent rows leave a single possible line for paired
differences. The line has a constant generator at all needed weights. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {Q U : Record q}
variable {f : RTree → R[X]} {H Z W : Trio R[X]}

theorem Against.reduce (h₀ : Against n Z (fun _ => 1)) (h₁ : Against n Z H) :
    X^n ∣ (H 0-H 2)*Z 0+(H 1-H 2)*Z 1 := by
  convert dvd_sub h₁.three (dvd_mul_of_dvd_right h₀.first (H 2)) using 1
  ring

theorem line_kernel (hh : (H 0).coeff 0 ≠ (H 2).coeff 0 ∨ (H 1).coeff 0 ≠ (H 2).coeff 0)
    (h₀ : Against n Z (fun _ => 1)) (h₁ : Against n Z H)
    (g₀ : Against n W (fun _ => 1)) (g₁ : Against n W H) (i : Fin 3) :
    Close n (Z 0*W i) (Z i*W 0) := by
  have hL := h₀.reduce h₁
  have hR := g₀.reduce g₁
  have hp : X^n ∣ Z 0*W 1-Z 1*W 0 := by
    rcases hh with h|h
    · apply cancel_cost (g:=H 0-H 2) (by rw [coeff_sub];exact sub_ne_zero.mpr h)
      convert dvd_sub (dvd_mul_of_dvd_left hL (W 1)) (dvd_mul_of_dvd_left hR (Z 1)) using 1
      ring
    apply cancel_cost (g:=H 1-H 2) (by rw [coeff_sub];exact sub_ne_zero.mpr h)
    convert dvd_sub (dvd_mul_of_dvd_left hR (Z 0)) (dvd_mul_of_dvd_left hL (W 0)) using 1
    ring
  fin_cases i
  · exact Close.refl ..
  · exact hp
  rw [Close]
  convert dvd_sub (dvd_sub (dvd_mul_of_dvd_left g₀.first (Z 0))
    (dvd_mul_of_dvd_left h₀.first (W 0))) hp using 1
  simp;ring

namespace Junction
variable (J : Junction P Q D)
include J

theorem paired_seg (i : Fin 3) : Q.seg (D.left i)=Q.seg (D.right i) := by
  rw [Record.seg,J.tight]
  exact (J.next.new_eq (by rw [← J.tight];exact Q.half)
    (J.index.left_all i) (J.index.right_all i)).mpr (J.index.paired i).symm

theorem independent_head :
    (rawHead Q D 0).coeff 0 ≠ (rawHead Q D 2).coeff 0 ∨
      (rawHead Q D 1).coeff 0 ≠ (rawHead Q D 2).coeff 0 := by
  by_contra! h
  have he (i) (hi : (rawHead Q D i).coeff 0 = (rawHead Q D 2).coeff 0) :
      Q.α (D.left i)=Q.α (D.left 2) := by
    rw [← sub_eq_zero,← signal_head J.step.trail (J.index.left_all _) (J.index.left_all _),
      coeff_sub]
    exact sub_eq_zero.mpr hi
  exact EndData.common_all D
    (fun i => congrArg (fun x:RTree => layer x.P Q.raw) (J.paired_seg i)) ⟨he _ h.1,he _ h.2⟩

theorem constant_unit : Against Q.raw (rawRow P D) (fun _ => 1) := by
  simp only [Against,rawRow,one_mul,← map_sum,J.row_sum,map_zero,dvd_zero]

theorem fixed (hf : Observable a k l h f) (i : Fin 3) :
    Close Q.raw (C (dRow P D 0) * pairedDiff D f i)
      (C (dRow P D i) * pairedDiff D f 0) :=
  line_kernel J.independent_head J.constant_unit J.fixed_weight
    ((paired_unit D (hf.first q)).short (below_k J.step.trail).le) (J.weight hf) i

theorem earlier_unit :
    (pairedDiff D (original P) 0).coeff 0 ≠ 0 := by
  rw [pairedDiff,signal_head J.step.old (J.index.left_all _) (J.index.right_all _)]
  exact sub_ne_zero.mpr (J.nz _)

theorem annihilate (hf : Observable a k l h f) (hn : n ≤ Q.raw)
    (hh : ∀ i, X^n ∣ pairedDiff D f i) :
    Against n (rawRow P D) (leftVals D f) := by
  have he := measured_pair (q:=q) (observe J.step.old) hf
    (hn.trans (below_k J.step.trail).le) hh
  have ht : Against n (leftVals D f)
      (fun i => pairedDiff D (original P) 0 * rawRow P D i) := by
    apply (he.exchange.scale (C (dRow P D 0))).same
    intro i
    rw [mul_comm]
    exact ((J.fixed (observe J.step.old) i).mono hn).symm
  exact (ht.unscale J.earlier_unit).exchange

end Junction
end StanleyM3.Three
