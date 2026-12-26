module
public import StanleyM3.Cross.MismatchCubic

/-! One functional for all the paired positions. Its values are kept as polynomials, without dividing by the common power. -/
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
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}


structure Probe (a s c k w H J d e δ σ : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin 3 → RTree) (P : Fin 3 → List RTree) : Prop
    extends Mismatch a 3 s c k w H J d e δ l h u v x y W P where
  start : 0<σ
  stop : σ<δ
  first : First3 σ (gapJ J δ x y)

theorem Mismatch.probe (p₀ : Mismatch a 3 s c k w H J d e δ l h u v x y W P) :
    ∃ σ,Probe a s c k w H J d e δ σ l h u v x y W P := by
  obtain ⟨σ,hσ,hδ,hf⟩ := p₀.first_gap
  exact ⟨σ,p₀,hσ,hδ,hf⟩

variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
include p₀

theorem Probe.vector : First3 σ (gapE a (J+δ) x y) := p₀.first_jump p₀.stop p₀.first

theorem Probe.total : X^(σ+2*k) ∣ ∑ i,gapE a (J+δ) x y i :=
  (p₀.cubic p₀.stop p₀.first le_rfl p₀.limit).total

theorem Probe.mean (hq : ∀ i,q ≤ orders x y i) (hn : n ≤ σ+2*k) (ht : n≤q) :
    X^n ∣ dot3 (gapE a (J+δ) x y) (cutP x) := by
  have h₀ := (p₀.cubic p₀.stop p₀.first (le_max_left (J+δ) q)
    (fun i => max_le (p₀.limit i) (hq i))).mean
  have hv : Low3 a (cutQ x-cutP x) := by
    intro i
    have hh := geom_close (truncate_Q (x i))
    rw [p₀.left_order] at hh
    exact hh
  have he := p₀.vector.low.dot hv
  rw [show dot3 (gapE a (J+δ) x y) (cutQ x-cutP x) =
    dot3 (gapE a (J+δ) x y) (cutQ x)-dot3 (gapE a (J+δ) x y) (cutP x) by
      simp only [dot3,Pi.sub_apply,mul_sub,sum_sub_distrib]] at he
  have hk := p₀.triple
  exact (dvd_sub_right (mono_dvd h₀ (show n ≤ min (σ+2*k) (max (J+δ) q) by omega))).mp
    (mono_dvd he (by omega))

theorem Probe.test (hb : b<J+δ) (hp : b ≤ J ∨ k<J) (hr : r ≤ k) (ht : r ≤ b)
    (he : ∀ i,Close r (cutE a b x i) (cutE a b x 0)) :
    X^(σ+k+r) ∣ dot3 (gapE a (J+δ) x y) (cutE a b x) :=
  (p₀.cubic p₀.stop p₀.first le_rfl p₀.limit).mark hr he
    (p₀.mixed hb hp p₀.stop hr ht)

theorem Probe.zero_sum : (∑ i,gapJ J δ x y i)=0 := by
  have hδ := p₀.short
  have hv := p₀.start
  have hk := p₀.short_delta
  have hg (i : Fin 3) : Close (δ+1) (gapE a (J+δ) x y i)
      (cutC J x 0*gapJ J δ x y i) := by
    have hh := geom_close (p₀.trunks (p₀.left_mem i) (p₀.left_mem 0))
    exact ((p₀.jump i).mono (by have := p₀.endpoint;omega)).trans
      ((hh.times (p₀.first.low i)).mono (by omega))
  have hh := (Close.sum univ (fun i _ => hg i)).symm.dvd (mono_dvd p₀.total (by omega : δ+1 ≤ σ+2*k))
  rw [← mul_sum] at hh
  exact low_degree (unit_cancel (cutC_zero ..) hh)
    ((vec_degree p₀.gap_degree).trans_lt (by omega))

end StanleyM3.Cross
