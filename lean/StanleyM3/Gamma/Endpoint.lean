module
public import StanleyM3.Gamma.AffinePath

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (Present)

theorem varied (g : Data a m s k l h u) :
    ∃ z ∈ l+h, label k z ≠ label k g.base := by
  by_contra! h
  exact g.varying (fun x hx y hy => (h _ hx).trans (h _ hy).symm)

theorem slope_base (g : Data a m s k l h u) :
    layer (slope (a-k) g.base) 0 = 1 := by
  rw [slope_at_zero (g.left _ g.mem) g.short,bit,ite_eq_left g.onepair.2.1.present]
  exact map_one _

theorem Gate.force (p : Gate g x y q w b j) (he : j=b+k) (hv : Level (l+h) k j) :
    Present g.base j := by
  by_contra hn
  obtain ⟨t,ht,ht'⟩ := varied g
  let A := slope (a-k) g.base
  let B := slope (a-j) g.base
  let D := label k t-label k g.base
  let R₀ := slope (a-j) t-B
  let S := (D*A) • Pairing.part (a-j) - (D*B) • Pairing.part (a-k)
  have h₀ : g.base ∈ l+h := by simp [g.mem]
  have hk := p.past
  have ha := p.half
  have hx := g.left _ g.mem
  have hw : WeightAt D k D := (weight_pure (show Pure k (label k t) from layer_pure ..)).sub
    (weight_pure (show Pure k (label k g.base) from layer_pure ..))
  have hl : Low j D := (low_layer _ hk.le).sub (low_layer _ hk.le)
  have hd : Direction a j (price a j 0) S :=
    ((p.full.stage.free le_rfl (.inr rfl)).scale (hl.mul (Shared.low_slope hx hk.le))).sub
      ((p.full.stage.free hk.le (.inr rfl)).scale (hl.mul (Shared.low_slope hx le_rfl)))
  have hc : Loss (a-2*k) S :=
    (loss_atom (hw.low.vanish_left A) (by omega)).minus
      (loss_atom (hw.low.vanish_left B) (by omega))
  have hB : layer B 0 = 0 := by
    unfold B
    rw [slope_at_zero hx ha,bit,ite_eq_right hn];exact map_zero _
  have hh : Starts k (A*R₀-B*D) := by
    have hu := p.endpoint_label he ht
    have hh := ((WeightAt.start A).mul hu).sub ((WeightAt.start B).mul hw)
    rw [zero_add,hB,zero_mul,sub_zero,show layer A 0=1 from slope_base g,one_mul] at hh
    exact ⟨hh.low,hh.value.trans_ne (sub_ne_zero.mpr ht')⟩
  apply forbidden g hd (by omega) hc hh
  intro z hz
  have h₁ := (p.slope_linear hv).det ht hz h₀
  have h₂ := slope_difference g.toPair g.failure g.common h₀ hz
  unfold S
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  change D*A*slope (a-j) z-D*B*slope (a-k) z = _
  unfold R₀ A B D
  linear_combination slope (a-k) g.base * h₁ -
    (label k t-label k g.base)*slope (a-j) g.base * h₂

end StanleyM3.Gamma
