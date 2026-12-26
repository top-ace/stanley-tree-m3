module
public import StanleyM3.Cross.Previous

/-! Consecutive backward steps force incompatible presence indicators at the same index. -/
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
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (p₀ : Probe a s c k w H (K+A₀) D (H-g) δ σ l h u v x y U (join x K T))
variable (r₀ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T
  (gapE a (K+A₀+δ) x y))

include p₀ r₀ in
theorem Probe.no_predecessor (hr : History a 3 s c k w H l h u v x y K d₀ h₀ W₀ P₀) :
    False := by
  cases hr with
  | first _ _ => exact p₀.no_first_step r₀ rfl
  | @next j d e b G D' W₁ U₁ P₁ T₁ h₀ f₁ =>
    obtain ⟨V₂,R₂,hs⟩ := h₀.record.stage
    have h₁ := p₀.previous_hit r₀
    have h₂ := SpanPair.mk f₁ hs r₀.old
    obtain ⟨κ',r₁⟩ := h₂.reverse p₀ h₀ (Nat.le_add_right ..) h₁
    have he := r₀.kern.unique r₁.shifted (r₁.index_lt.trans r₁.young.alpha_lt) r₁.via
    subst κ'
    have hk := r₀.index_lt.trans r₀.step_lt
    have hm := p₀.at_shift r₁ (hk.trans_le r₀.short)
      (fun z hz z' hz' => (r₀.change.prior z hz z' hz').mono (by omega)) (by omega)
    exact hm.2 (p₀.shift_present r₀).1

theorem Probe.no_history (p : Probe a s c k w H J d e δ σ l h u v x y W P)
    (hr : History a 3 s c k w H l h u v x y J d e W P) : False := by
  cases hr with
  | first _ _ => exact p.excludes_initial rfl
  | @next j d e b G D' W₁ U₁ P₁ T₁ h₀ f₁ =>
    obtain ⟨V₂,R₂,hs⟩ := h₀.record.stage
    obtain ⟨V₃,R₃,ht⟩ := f₁.record.stage
    obtain ⟨κ',r₁⟩ := (SpanPair.mk f₁ hs ht).reverse p h₀ le_rfl (p.last ht)
    exact p.no_predecessor r₁ h₀

theorem Mismatch.no_history (p : Mismatch a 3 s c k w H J d e δ l h u v x y W P)
    (hr : History a 3 s c k w H l h u v x y J d e W P) : False := by
  obtain ⟨_,hp⟩ := p.probe
  exact hp.no_history hr

theorem threeback (op : Opening a 3 s c k w H l h u v x y) : False := by
  obtain ⟨_,_,_,_,_,_,hr,hw⟩ := op.firstwrong
  exact hw.no_history hr

end StanleyM3.Cross
