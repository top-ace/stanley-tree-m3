module
public import StanleyM3.Cross.RootRun

/-! The first new variation of three branches must still be paired. The proof works also when the test mark can repeat. -/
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
variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
variable {κ : ℕ}

include p₀

theorem Probe.root_clash (hr : RootRun a s c k w H κ l h u v x y)
    (hh : Hit (σ+κ) (phi (gapE a (J+δ) x y) (cells (cutP x) k)))
    (hq : ∀ i,σ+(k+κ)<orders x y i) : False := by
  have hk := hr.short.trans hr.hlt
  exact charge_contra hh p₀.vector.low p₀.total hk p₀.profile_flat
    (fun _ _ hj => hr.coefficient hj)
    (p₀.mean (q:=σ+(k+κ)+1) hq (by omega) le_rfl)

theorem Probe.excludes_initial (hj : J=k) : False := by
  subst J
  obtain ⟨α,β,h₀⟩ := p₀.toRecord.stage
  obtain ⟨hl,hh⟩ := p₀.theta h₀ (p₀.last h₀)
  let κ := α+β-k
  have hκ : κ<α := by have := h₀.beta_lt;unfold κ;omega
  have hδ : σ+κ<δ := p₀.index_bound h₀ hκ hh
  have hm := p₀.first_margin h₀ rfl hκ hh
  have hk := p₀.short.trans p₀.reduced
  have hp := p₀.triple
  have he : κ<H := by omega
  have hv (i : Fin 3) : σ+(k+κ)<orders x y i := by have := p₀.limit i;omega
  have hr : RootRun a s c k w H κ l h u v x y :=
    ⟨p₀.toOpening,he,by omega,fun z hz z' hz' => (p₀.prior z hz z' hz').mono (by omega),
      fun i => by have := hv i;omega⟩
  exact p₀.root_clash hr hh hv

theorem Probe.delayed : k<J := lt_of_le_of_ne p₀.endpoint fun h => p₀.excludes_initial h.symm

omit p₀ in
theorem Mismatch.delayed (f : Mismatch a 3 s c k w H J d e δ l h u v x y W P) : k<J := by
  obtain ⟨_,p⟩ := f.probe
  exact p.delayed

end StanleyM3.Cross
