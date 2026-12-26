module
public import StanleyM3.SixDetails.BackIndicator

/-! One backward step.  The hypotheses on the mean and the diagonal
orders in the paper follow from the recorded history in the application.
The reciprocal test is written with its unit denominators cleared. -/
@[expose] public section
noncomputable section
namespace StanleyM3.SixDetails
open Polynomial Finset RTree M3 StanleyM3.Path Cross
open StanleyM3.Disjoint (Series Close mono_dvd)
open scoped Classical
variable {a s c k w H J d e δ n i κ K h₀ d₀ A₀ g D V V₀ V₁ R₁ σ : ℕ}
variable {l h u v : Multiset RTree}
variable {x y W U W₀ : Fin 3 → RTree} {P P₀ : Fin 3 → List RTree} {T : List RTree}
variable {F : TripleSeries} {A : Series} {z : RTree}

variable (p : Probe a s c k w H J d e δ σ l h u v x y W P)
variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)

include p f in
theorem backward (hr : History a 3 s c k w H l h u v x y K d₀ h₀ W₀ P₀)
    (hb : K+A₀ ≤ J)
    (hv : X^(σ+(V₁+R₁)+1) ∣ singleRow (gapE a (J+δ) x y) (cutC (K+A₀) x)) :
    ∃ κ, A₀=V ∧ V₁+R₁=V+κ ∧ 0<κ ∧ κ<V₁ ∧ V₁+R₁<d₀ ∧
      V₀-V=R₁-V₁ ∧ (V₀-V=0 ∨ V₀-V=κ) ∧
      (∃ R : Const3, Hit (σ+κ) (phi (gapE a (J+δ) x y) R)) ∧
      (∀ t,0<t → t<k → ∀ R : Const3,Hit (σ+t) (phi (gapE a (J+δ) x y) R) → t=κ) ∧
      ∀ n₀,n₀≤H-g → K+A₀+n₀≤J+δ → Known l h (K+A₀) (n₀-1) →
        ∀ n<n₀, ∀ z∈l+h,
          indicator z (K+A₀+n) = indicator z (K+n) -
            (if κ≤n then indicator z (K+(n-κ)) else 0) := by
  obtain ⟨κ,r⟩ := f.reverse p hr hb (f.young.reverse p hb hv)
  refine ⟨κ,r.dist,r.next_index,r.shifted,r.index_lt,r.length_gt,r.gap_eq,r.gap_choice,
    ⟨_,r.via⟩,fun _ hp hk _ h => r.kern.unique hp hk h,?_⟩
  intro n₀ hn₀ hlim hp n hn z hz
  have hc : Known l h (K+A₀) n := fun t ht t' ht' => (hp t ht t' ht').mono (by omega)
  have hd : k<J := by have := f.endpoint;have := f.distance;omega
  have hl := hn.trans_le hn₀
  exact global_indicator r hl hc (p.test (by omega) (.inr hd) r.young.alpha_lt.le
    ((r.young.alpha_lt.le.trans r.young.endpoint).trans (Nat.le_add_right ..))
    (fun i => r.extension_flat hl hc i 0)) hz

end StanleyM3.SixDetails
