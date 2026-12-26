module
public import StanleyM3.Cross.BackSlice

/-! A shift by the intrinsic index propagates presence at the older position and absence at the newer one. -/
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
variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
variable (p₁ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T (gapE a (J+δ) x y))

include p₀ p₁

theorem Probe.proceed (hn : n<H-g) (hc : Known l h (K+A₀) n) (hb : K+A₀+n<J+δ)
    (hk : κ≤n) (hp : Present (cutAt x K 0) (n-κ)) :
    Present (cutAt x K 0) n ∧ ¬Present (cutAt x K 0) (A₀+n) := by
  apply p₁.indicators hn hc hk hp
  exact p₀.test hb (.inr p₀.delayed) p₁.young.alpha_lt.le
    ((p₁.young.alpha_lt.le.trans p₁.young.endpoint).trans (Nat.le_add_right ..))
    (fun i => p₁.extension_flat hn hc i 0)

theorem Probe.at_shift (hk : κ<H-g) (hc : Known l h (K+A₀) κ) (hb : K+A₀+κ<J+δ) :
    Present (x 0) (K+κ) ∧ ¬Present (x 0) (K+A₀+κ) := by
  have h₁ := p₀.proceed p₁ hk hc hb le_rfl (by rw [Nat.sub_self];exact present_zero _)
  have hv := p₁.plenty
  have hr := p₁.young.bound.trans p₁.young.alpha_lt.le
  have hK := p₁.present_J _ (p₁.left_mem 0)
  rw [add_assoc,← present_shift hK (by rw [p₁.left_order];omega),
    ← present_shift hK (by rw [p₁.left_order];omega)]
  exact h₁

omit p₀ p₁ in
theorem maximum_position (z : RTree) (hp : 0<δ)
    (hk : 0<κ)
    (hs : ∀ n,n<δ → κ≤n → Present z (n-κ) → Present z n) :
    ∃ j,Present z j ∧ j<δ ∧ δ≤j+κ := by
  let I := (range δ).filter (Present z)
  have hh : I.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr hp,present_zero _⟩⟩
  let j := I.max' hh
  obtain ⟨hv,hj⟩ := mem_filter.mp (I.max'_mem hh)
  refine ⟨j,hj,mem_range.mp hv,?_⟩
  by_contra! he
  have ht : j+κ∈I := mem_filter.mpr ⟨mem_range.mpr he,hs _ he (by omega)
    (by rw [Nat.add_sub_cancel];exact hj)⟩
  exact Nat.not_le_of_gt (Nat.lt_add_of_pos_right hk : j<j+κ) (I.le_max' _ ht)

omit p₀ p₁
variable (p : Probe a s c k w H (K+A₀) D (H-g) δ σ l h u v x y U (join x K T))
variable (r₀ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T
  (gapE a (K+A₀+δ) x y))
include p r₀

theorem Probe.index_room : σ+κ<δ :=
  p.index_bound r₀.young r₀.index_lt r₀.via

theorem Probe.shift_present : Present (x 0) (K+κ) ∧ ¬Present (x 0) (K+A₀+κ) := by
  have h₁ := p.index_room r₀
  have hh := p.short
  exact p.at_shift r₀ (by omega) (fun z hz z' hz' => (p.prior z hz z' hz').mono (by omega))
    (by omega)

theorem Probe.distance_room : D+δ≤V₁+R₁ := by
  obtain ⟨j,hj,hl,hv⟩ := maximum_position (cutAt x K 0) p.distance r₀.shifted
    (fun n hn hk hp => (p.proceed r₀ (hn.trans_le p.short)
      (fun z hz z' hz' => (p.prior z hz z' hz').mono (by omega)) (by omega) hk hp).1)
  have hh := p.short.trans r₀.young.bound
  have ht := r₀.step_lt
  have hd := r₀.before_gap (show j<A₀ by omega) hj
  have hs := r₀.dist
  have hk := r₀.next_index
  omega

end StanleyM3.Cross
