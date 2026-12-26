module
public import StanleyM3.Path.Truncation
public import StanleyM3.Connected.Xi
public import StanleyM3.Connected.Reconstruction

/-! First differences with or without geometric specialization. The off-path
product has constant layer one, so it leaves the first unequal layer unchanged. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree M3 Polynomial HFT.High

variable {x y z w : RTree} {i j k d L : ℕ}

theorem layer_sub (f g : R) (k : ℕ) : layer (f-g) k = layer f k - layer g k := by
  simp [layer]

theorem off_lead {A : Type} [CommRing A] (π : R →+* A)
    (p : List RTree) (f : R) (h : ∀ i < k, π (layer f i) = 0) :
    π (layer (off p * f) k) = π (layer f k) := by
  rw [layer, map_mul, coeff_mul, map_sum]
  rw [Finset.sum_eq_single_of_mem (0, k) (by simp)]
  · change π (layer (off p) 0 * layer f k) = _
    rw [off_zero, one_mul]
  rintro ⟨i, j⟩ hij hne
  simp only [Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hij hne
  change π (layer (off p) i * layer f j) = _
  rw [map_mul, h j (by omega), mul_zero]

theorem plug_lead {A : Type} [CommRing A] (π : R →+* A)
    (p : List RTree) (ho : x.order = y.order) (hk : k < x.order)
    (h : ∀ i < k, π (layer (x.P-y.P) i) = 0) :
    π (layer ((plug p x).P - (plug p y).P) k) = π (layer (x.P-y.P) k) := by
  rw [layer_sub, truncate_path p x _ hk, truncate_path p y _ (hk.trans_eq ho),
    ← layer_sub, ← mul_sub, off_lead π p _ h]

/-- The same first weight and the same leading difference, as in (segfirst). -/
theorem first_variation (p : List RTree) (ho : x.order = y.order) (hne : x ≠ y) :
    ∃ k, 0 < k ∧ k < x.order ∧
      Starts k (x.P-y.P) ∧ Starts k ((plug p x).P-(plug p y).P) ∧
      layer ((plug p x).P-(plug p y).P) k = layer (x.P-y.P) k := by
  let k := first (x.P-y.P)
  have hs : Starts k (x.P-y.P) := starts (sub_ne_zero.mpr (mt (fun h => P_injective h) hne))
  have hk : k < x.order := by
    by_contra! hh
    exact hne (P_injective (agree_sub.mp hs.1 |>.mono hh |>.eq_of_bound x.P_degree
      (y.P_degree.trans_eq ho.symm)))
  have hp : 0 < k := Nat.pos_of_ne_zero (fun he => hs.2 (by rw [he, layer_sub, P_zero, P_zero, sub_self]))
  have he : layer ((plug p x).P-(plug p y).P) k = layer (x.P-y.P) k :=
    plug_lead (RingHom.id R) p ho hk (agree_zero.mp hs.1)
  exact ⟨k, hp, hk, hs, ⟨agree_sub.mpr ((same_prefix p ho hk.le).mpr (agree_sub.mp hs.1)),
    he.trans_ne hs.2⟩, he⟩

/-- At order d the first d-1 layers already determine the tree under
the substitution sending every weight-i monomial to its ξ-polynomial. -/
theorem geometric_prefix (ho : x.order = y.order)
    (he : ∀ i < x.order - 1, barR (layer (x.P-y.P) i) = 0) : x = y := by
  have hcut : HFT.cut x.order (x.P-y.P) = x.P-y.P := by
    rw [map_sub, HFT.cut_P x le_rfl, HFT.cut_P y ho.ge]
  have hx := order_children x
  have hy := order_children y
  suffices x.children = y.children by rw [← node_children x, this, node_children]
  apply Connected.forest_prefix_geo (by omega)
  intro i hi
  have hh : Connected.geo (layer (x.P-y.P) i) = 0 := by
    ext v
    rw [coeff_zero]
    apply Connected.geo_layer_low (v := v+1) hcut _ v (by omega)
    intro j _
    rw [he i (by omega), coeff_zero]
  rw [layer_sub, map_sub, sub_eq_zero] at hh
  exact hh

theorem geometric_variation (p : List RTree) (ho : x.order = y.order) (hne : x ≠ y) :
    ∃ k, 0 < k ∧ k + 2 ≤ x.order ∧
      (∀ i < k, barR (layer (x.P-y.P) i) = 0 ∧
        barR (layer ((plug p x).P-(plug p y).P) i) = 0) ∧
      barR (layer (x.P-y.P) k) ≠ 0 ∧
      barR (layer ((plug p x).P-(plug p y).P) k) = barR (layer (x.P-y.P) k) := by
  have hh : ∃ k, k < x.order-1 ∧ barR (layer (x.P-y.P) k) ≠ 0 := by
    by_contra! h
    exact hne (geometric_prefix ho h)
  let k := Nat.find hh
  obtain ⟨hk, hn⟩ := Nat.find_spec hh
  change k < x.order-1 at hk
  have hp : 0 < k := Nat.pos_of_ne_zero (fun he => hn (by
    change barR (layer (x.P-y.P) k) = 0
    rw [he, layer_sub, P_zero, P_zero, sub_self, map_zero]))
  have hl (i : ℕ) (hi : i < k) : barR (layer (x.P-y.P) i) = 0 := by
    by_contra hi'
    exact Nat.find_min hh hi ⟨by omega, hi'⟩
  refine ⟨k, hp, by omega, ?_, hn, plug_lead barR p ho (by omega) hl⟩
  intro i hi
  exact ⟨hl i hi, (plug_lead barR p ho (show i < x.order by omega)
    (fun j hj => hl _ (hj.trans hi))).trans (hl i hi)⟩

theorem changing_segment (hp : SameThrough x y i) (hx : Consecutive x i j)
    (hy : Consecutive y i j) (hb : 2*j ≤ x.order) (hne : upper x j ≠ upper y j) :
    ∃ v w, v.order = j-i ∧ w.order = j-i ∧ v ≠ w ∧
      upper x j = plug (route x i) v ∧ upper y j = plug (route x i) w ∧
      lower x i = link v (lower x j) ∧ lower y i = link w (lower y j) := by
  have hij := hx.2.2.1
  obtain ⟨v, _, hv, hv', h1⟩ := segment hx (by omega)
  obtain ⟨w, _, hw, hw', h2⟩ := segment hy (by rw [← hp.order]; omega)
  rw [← hp.route_eq le_rfl (by omega)] at h2
  exact ⟨v, w, hv', hw', fun e => hne (by rw [h1, h2, e]), h1, h2, hv, hw⟩

end StanleyM3.Path
