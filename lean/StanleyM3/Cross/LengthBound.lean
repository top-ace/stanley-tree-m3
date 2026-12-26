module
public import StanleyM3.Cross.SafeFrame

/-! Close comparison at every earlier position excludes short predecessor segments. -/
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
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
variable (g₀ : Stage a k K d₀ h₀ α β x)

include p₀

theorem Probe.constant_zero : ∑ i,pi0 (gapE a (J+δ) x y) σ i=0 := by
  rw [const_sum,X_pow_dvd_iff.mp p₀.total σ (by have := p₀.positive;omega),map_zero]

theorem Probe.safe_earlier
    (hk : Kernel3 k σ κ (gapE a (J+δ) x y))
    (hv : V<d₀) (hn : n≤2*V) (hn' : n≤κ+V+1)
    (hb : K≤J) (hr : History a 3 s c k w H l h u v x y K d₀ h₀ W₀ P₀) :
    SafePath (pi0 (gapE a (J+δ) x y) σ) V n P₀ := by
  induction hr with
  | first op f => exact common_path p₀.constant_zero _
  | @next K d₁ e₁ A g D W₁ U P₁ T h₀ f ih =>
    obtain ⟨α,β,hg⟩ := h₀.record.stage
    have hl := f.total
    have ht := f.short
    have hh := hg.bound
    have ha := hg.order
    have hd := hg.high
    have hv' : V<α := by omega
    have hk' := hg.beta_lt
    have hl' := hg.test p₀ (by omega)
    have hs := hk.null (Y:=cutE a K x) hg.contact (by omega : min n d₁ ≤ κ+α)
      (by omega) (mono_dvd hl' (by omega))
    have h₁ := hg.segment_safe h₀.record hv'.le hs
    have h₂ := (ih (by omega) (by omega)).append (SafePath.cons h₀.record.size h₁ SafePath.nil)
    have h₃ := h₂.append (common_path p₀.constant_zero T)
    rw [show join x K T=(fun i => P₁ i++[W₁ i]++T) from funext fun i => by
      rw [join,h₀.record.route_J]]
    exact h₃

theorem Probe.safe_input (hk : Kernel3 k σ κ (gapE a (J+δ) x y))
    (hn : n≤2*k) (hn' : n ≤ κ+k) (hv : V≤k) :
    Safe (pi0 (gapE a (J+δ) x y) σ) V n (cutP x) := by
  have hp := p₀.stop.trans p₀.short_delta
  have hm := p₀.mean (q:=3*k) (fun i => (p₀.late_diag p₀.delayed i).le)
    (n:=σ+n) (by omega) (by omega)
  exact ⟨p₀.profile_flat.mono hv,hk.null p₀.profile_flat hn' hn hm⟩

include g₀

theorem Stage.long_predecessor (hr : History a 3 s c k w H l h u v x y K d₀ h₀ W₀ P₀)
    (hb : K≤J) (hk : 0<κ) (hl : κ<α)
    (hh : Hit (σ+κ) (phi (gapE a (J+δ) x y) (cells (cutC K x) α))) :
    α+κ<d₀ := by
  have hv := g₀.alpha_lt
  have hp := g₀.order.trans_lt g₀.high
  have h₀ : cells (cutC K x) α=cells (cutE a K x) α :=
    funext fun i => (g₀.leading i).symm.coeff hp
  rw [h₀] at hh
  have hx := to_kernel p₀.vector p₀.total hk (hl.trans hv) hh
  have ht := g₀.test p₀ hb
  have he := hx.critical hk (hl.trans hv) hh g₀.contact hv (mono_dvd ht (by omega))
  by_contra! hD
  apply he.2
  have hh' := p₀.safe_earlier hx hp (by omega : α+κ+1≤2*α) (by omega) hb hr
  have hm := p₀.safe_input hx (by omega : α+κ+1≤2*k) (by omega) hv.le
  have h₁ := g₀.mark_safe hr.record le_rfl (by omega) p₀.constant_zero
    (mono_dvd he.1 (by omega)) hh' hm
  exact X_pow_dvd_iff.mp h₁ _ (Nat.lt_succ_self _)

end StanleyM3.Cross
