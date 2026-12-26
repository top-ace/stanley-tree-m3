module
public import StanleyM3.Cross.MismatchRoom

/-! Products of three genuine branches satisfy the centered cubic bounds. -/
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
variable (p₀ : Mismatch a 3 s c k w H J d e δ l h u v x y W P)

include p₀

theorem Mismatch.free_deriv : Agree (a+s+(J+δ)+1)
    (pderiv (a-(J+δ)) (core l h)) 0 := by
  have hh := p₀.core_low.pd (a-(J+δ))
  rw [map_zero] at hh
  have hv := p₀.beyond
  norm_num at hh
  exact hh.mono (by omega)

theorem Mismatch.cubic (hs : σ<δ) (hf : First3 σ (gapJ J δ x y))
    (hq : J+δ ≤ q) (hl : ∀ i,q ≤ orders x y i) :
    Cubic k σ q (J+δ) (cutE a (J+δ) x) (cutE a (J+δ) y) (cutQ x) (cutQ y) := by
  have hk := p₀.endpoint
  have hd := p₀.short_delta
  have ha := p₀.triple
  refine ⟨by omega,hq,cutQ_zero ..,?_,?_,p₀.q_low hl,(p₀.first_jump hs hf).low,p₀.jump_degree,
    ?_,?_⟩
  · intro i
    exact (geom_close (p₀.failure.prefix.qagree p₀.toPair (by omega)
      (p₀.left_mem i) (p₀.left_mem 0)))
  · intro i
    exact (geom_close (p₀.rho_uniform 0 i).symm)
  · have he := geom_low (p₀.free_deriv.mono (show σ+2*k≤a+s+(J+δ)+1 by omega))
    rwa [core,map_sub,map_sub,single_product p₀.paired.left,single_product p₀.paired.right] at he
  have h₀ := p₀.free_deriv.pd a
  rw [map_zero] at h₀
  have he := geom_low (h₀.mono (show J+δ+1≤a+s+(J+δ)+1-a by omega))
  rwa [core,map_sub,map_sub,map_sub,head_product p₀.paired.left p₀.left_order,
    head_product p₀.paired.right p₀.right_order] at he

theorem Mismatch.repeated (hb : b ≤ J ∨ k<J) :
    X^(3*k) ∣ singleRow (cutB a (J+δ) b x) (cutQ x)-singleRow (cutB a (J+δ) b x) (cutQ y) := by
  rcases hb with hb|hb
  · simp [p₀.clear_B hb,singleRow,triple]
  exact same_error (p₀.q_low (fun i => (p₀.late_diag hb i).le)) _

theorem Mismatch.mixed (hb : b<J+δ) (hp : b ≤ J ∨ k<J)
    (hs : σ<δ) (hr : r ≤ k) (ht : r ≤ b) :
    X^(σ+k+r) ∣ mixedRow (cutE a (J+δ) x) (cutE a b x) (cutQ x) -
      mixedRow (cutE a (J+δ) y) (cutE a b x) (cutQ y) := by
  have hk := p₀.endpoint
  have hd := p₀.short_delta
  have hv := p₀.beyond
  have h₀ := p₀.free_deriv.pd (a-b)
  rw [map_zero] at h₀
  have h₁ := geom_low (h₀.mono (show σ+k+r ≤ a+s+(J+δ)+1-(a-b) by omega))
  rw [core,map_sub,map_sub,map_sub,mixed_product p₀.paired.left,mixed_product p₀.paired.right,
    ← p₀.same_E hb,← p₀.same_B hb,add_sub_add_comm] at h₁
  exact (dvd_add_right (mono_dvd (p₀.repeated hp) (by omega))).mp h₁

end StanleyM3.Cross
