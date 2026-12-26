module
public import StanleyM3.Cross.FunctionalRows

@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path Finset
open scoped Classical
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
variable {a m s c k w H J n d e δ σ α β b j r q K : ℕ} {l h u v : Multiset RTree}
variable {x y W : Fin 3 → RTree} {P : Fin 3 → List RTree}
variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)

/-- Paper equation (phi). The test at b also applies if all three
entries coincide. Δ is uniform over every earlier paired record. -/
structure FunctionalBounds (a k J δ σ : ℕ) (x y : Fin 3 → RTree)
    (L : ΦVector →ₗ[ΦRing] ΦRing) : Prop where
  representation : ∀ A, varT^σ * L A = ∑ i,geometricSeries (gapE a (J+δ) x y i)*A i
  attached : ∀ i,Close (J+δ) (gapE a (J+δ) x y i) (cutC J x i * gapJ J δ x y i)
  positive : 1≤σ
  strict : σ<δ
  first : First3 σ (gapJ J δ x y)
  zero_sum : (∑ i,gapJ J δ x y i)=0
  reciprocal : varT^(J+δ-σ) ∣ L (seriesVec (cutC J x))⁻¹
  endpoint : J < J+δ-σ
  constant : varT^(2*k) ∣ L 1
  mark : ∀ b ≤ J, varT^(k+commonDepth k (cutE a b x)) ∣ L (seriesVec (cutE a b x))
  mean : ∀ q, (∀ i,q ≤ orders x y i) → varT^(min (2*k) (q-σ)) ∣ L (pairedMean a x y)
  records : ∃ Δ, ∀ {K d e α β}, Stage a k K d e α β x → K≤J →
    β-α=Δ ∧ (varT^(2*α+Δ+1) ∣ L (seriesVec (cutC K x))⁻¹ →
      varT^(2*α+Δ) ∣ L (seriesVec (cutC K x)) ∧
      PowerSeries.coeff (2*α+Δ) (L (seriesVec (cutC K x))) ≠ 0)

include p₀ in
theorem Probe.phi_bounds :
    FunctionalBounds a k J δ σ x y (recordFunctional (gapE a (J+δ) x y) σ) := by
  refine ⟨phi_weight p₀.vector.low,p₀.jump,p₀.start,p₀.stop,p₀.first,p₀.zero_sum,
    p₀.phi_inverse_path,by have := p₀.stop;omega,p₀.phi_total,
    fun _ hb => p₀.phi_mark hb,fun _ hq => p₀.phi_mean hq,?_⟩
  obtain ⟨u₀,r₀,g⟩ := p₀.toRecord.stage
  obtain ⟨_,_,_,h⟩ := g.test3 p₀ le_rfl
  refine ⟨r₀-u₀,?_⟩
  intro K d₁ e₁ U R hst hK
  obtain ⟨_,_,_,ht⟩ := hst.test3 p₀ hK
  have hh := ht.gap h
  have he : 2*U+(r₀-u₀) = U+R := by have := hst.order;omega
  rw [he]
  refine ⟨hh,fun hv => phi_hit p₀.vector.low (hst.reverse p₀ hK ?_)⟩
  rw [phi_inverse p₀.vector.low (cutC_zero x K),← add_assoc] at hv
  exact hv

theorem Mismatch.phi (q : Mismatch a 3 s c k w H J d e δ l h u v x y W P) :
    ∃ σ,FunctionalBounds a k J δ σ x y (Cross.recordFunctional (gapE a (J+δ) x y) σ) := by
  obtain ⟨σ,hp⟩ := q.probe
  exact ⟨σ,hp.phi_bounds⟩


include p₀

theorem Probe.jump_Q (i : Fin 3) :
    gapJ J δ x y i =
      geom (underneath J δ (x i)).Q - geom (underneath J δ (y i)).Q := by
  have he := geom_U ((p₀.arrival (p₀.left_mem i)).trans (p₀.arrival (p₀.right_mem i)).symm)
  rw [Q_eq,Q_eq,map_add,map_add,he,add_sub_add_right_eq_sub]
  rfl

theorem Probe.mean_at_zero (i : Fin 3) :
    2*pairedMean a x y i =
      geometricSeries (geom (subst a 0 (x i).Q)) + geometricSeries (geom (subst a 0 (y i).Q)) := by
  have hs (z : RTree) (h : z.order=a) : subst a 0 z.Q=z.Q-p a := by
    subst a
    have ht := Below.subst_eq (tail_low z) 0
    rw [tailQ,map_sub,subst_at,sub_zero] at ht
    exact ht
  have h₂ : (2:ΦRing)*(2:ΦRing)⁻¹=1 := PowerSeries.mul_inv_cancel _ (by rw [map_ofNat];exact two_ne_zero)
  rw [hs _ (p₀.left_order i),hs _ (p₀.right_order i),map_sub,map_sub,map_sub,map_sub]
  simp only [pairedMean,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul,
    seriesVec,cutQ]
  linear_combination (geometricSeries (geom (x i).Q)+geometricSeries (geom (y i).Q))*h₂

end StanleyM3.Cross
