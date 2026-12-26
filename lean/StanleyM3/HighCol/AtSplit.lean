module
public import StanleyM3.HighCol.Stem

/-! At the r-edge the frame contributes J and the lower tree contributes
−J in the first varying ordinary degree. The derivative inside the lower
tree has weight strictly less than r-i. Thus the two layers at and above
that boundary can be compared without any additional path choices. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open Connected (pderiv_complete pderiv_layer)
variable {d i r n a h : ℕ} {F G H J L : R} {x y z u v w : RTree}

theorem Near.derive_last (hd : 0 < d) (hi : d ≤ i) (he : Near d h F G)
    (hz : pderiv i (part d h (F-G)) = 0) :
    Near d h (pderiv i F) (pderiv i G) := by
  intro k hk
  rw [← deriv_part hd hi, ← deriv_part hd hi]
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with h' | h'
  · rw [← Nat.succ_eq_add_one, h', ← sub_eq_zero, ← map_sub, ← part_sub, hz]
  rw [he _ h']

theorem deriv_Q_first (hz : z.order = r) (hw : w.order = r) (hi : 0 < i) (hi' : i ≤ r)
    (he : Near d h (pderiv i z.P) (pderiv i w.P)) :
    part d h (pderiv i z.Q - pderiv i w.Q) =
      part d h (pderiv i (z.P-w.P)) + layer (part d h (z.P-w.P)) (r-i) := by
  have ht := (he.complete (r-i)) h (Nat.lt_succ_self _)
  rw [Q_eq, Q_eq, map_add, map_add, U, U, hz, hw,
    pderiv_complete _ hi hi', pderiv_complete _ hi hi', map_sub]
  simp only [part_add, part_sub, layer_part, Path.layer_sub, ht]
  ring

theorem Trace.split_data (ht : Trace d h L J (link u z) (link v w))
    (hd : 0 < d) (hdr : d < r) (hL : Shape d r L)
    (hz : z.order = r) (hw : w.order = r) (hu : u.order ≤ d) (hv : v.order ≤ d) :
    Near d h u.P v.P ∧ part d h (u.P-v.P) = J ∧
    Near d h z.P w.P ∧ part d h (z.P-w.P) = -J := by
  have ho := hz.trans hw.symm
  obtain ⟨hf, he⟩ := ht.frame hd (hdr.le.trans_eq hz.symm) hu hv ho
  rw [hz, hL.monic, one_mul] at he
  obtain ⟨hn, hh⟩ := near_succ.mp ht.near
  have hy := near_tail hf ho hn
  rw [link_first hf ho hy, he] at hh
  exact ⟨hf, he, hy, eq_neg_of_add_eq_zero_right hh⟩

/-- The correction at weight r-i comes from completing the lower tree.
The ordinary leading parts in the two subtrees cancel before differentiation. -/
theorem Trace.split_mark (ht : Trace d h L J (link u z) (link v w))
    (hd : 0 < d) (hdr : d < r) (hL : Shape d r L)
    (hz : z.order = r) (hw : w.order = r) (hu : u.order ≤ d) (hv : v.order ≤ d)
    (hi : d ≤ i) (hi' : i < r) :
    pderiv i L * J = J * (number z i : R) +
      (part d h (pderiv i (z.P-w.P)) - layer J (r-i)) := by
  obtain ⟨hf, he, hy, hh⟩ := ht.split_data hd hdr hL hz hw hu hv
  have hj : pderiv i J = 0 := he ▸ deriv_part_small hi hu hv h
  have ho := hz.trans hw.symm
  have hp := hy.derive_last hd hi (by rw [hh, map_neg, hj, neg_zero])
  have hq := (hy.toQ ho).derive_last hd hi
    (by rw [hy.leading_Q ho, hh, map_neg, hj, neg_zero])
  have hm := ht.high i hi
  rw [deriv_part hd hi, map_sub, derive_link (hu.trans hi), derive_link (hv.trans hi),
    hf.product_first hq, he, deriv_Q_const d (hi'.trans_eq hz.symm), part_P_zero, one_mul,
    deriv_Q_first hz hw (hd.trans_le hi) hi'.le hp, hh, show layer (-J) (r-i) = -layer J (r-i)
      by simp [layer], ← sub_eq_add_neg] at hm
  exact hm.symm

theorem vanish_above (hz : z.order = r) (hw : w.order = r) (hi : r ≤ n+i) (d h : ℕ) :
    layer (part d h (pderiv i (z.P-w.P))) n = 0 := by
  have h₁ : layer (z.P-w.P) (n+i) = 0 := by
    rw [Path.layer_sub, show layer z.P (n+i) = 0 from
      coeff_eq_zero_of_natDegree_lt (z.P_degree.trans_le (hz.trans_le hi)),
      show layer w.P (n+i) = 0 from coeff_eq_zero_of_natDegree_lt
        (w.P_degree.trans_le (hw.trans_le hi)), sub_zero]
  have h₂ := pderiv_layer (z.P-w.P) (n+i) i
  rw [h₁, map_zero, ite_eq_left (by omega), Nat.add_sub_cancel] at h₂
  rw [layer_part, ← h₂, part, map_zero, coeff_zero]

theorem layer_const_mul (c : ℚ) (F : R) (n : ℕ) :
    layer (MvPolynomial.C c * F) n = MvPolynomial.C c * layer F n := by
  have hc : wt (MvPolynomial.C c) = C (MvPolynomial.C c) := by
    simp [wt, algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [layer, map_mul, hc, coeff_C_mul]
  rfl

theorem Trace.scalar (ht : Trace d h L J (link u z) (link v w))
    (hd : 0 < d) (hdr : d < r) (hL : Shape d r L)
    (hz : z.order = r) (hw : w.order = r) (hu : u.order ≤ d) (hv : v.order ≤ d)
    (hi : d ≤ i) (hi' : i < r) {c : ℚ} (hc : pderiv i L = MvPolynomial.C c)
    (hn : r-i ≤ n) (hj : layer J n ≠ 0) :
    c = (number z i : ℚ) - if n = r-i then 1 else 0 := by
  have he := ht.split_mark hd hdr hL hz hw hu hv hi hi'
  rw [hc, mul_comm J, ← map_natCast (MvPolynomial.C (σ := ℕ) (R := ℚ)) (number z i)] at he
  have hh := congrArg (fun A => layer A n) he
  rw [layer_const_mul, Connected.layer_add, layer_const_mul, Path.layer_sub,
    vanish_above hz hw (by omega), zero_sub] at hh
  have hp : layer (layer J (r-i)) n = if n = r-i then layer J n else 0 := by
    rw [layer, layer_pure, coeff_C_mul_X_pow]
    split
    · next h' => rw [h']
    rfl
  rw [hp] at hh
  apply MvPolynomial.C_injective (σ := ℕ)
  apply mul_right_cancel₀ hj
  rw [hh, map_sub, sub_mul]
  split <;> simp [sub_eq_add_neg]

theorem Trace.no_split (ht : Trace d h L J (link u z) (link v w))
    (hd : 0 < d) (hdr : d < r) (hL : Shape d r L) (hJ : J ≠ 0)
    (hz : z.order = r) (hw : w.order = r) (hu : u.order ≤ d) (hv : v.order = u.order) :
    False := by
  have hvd := hv.trans_le hu
  obtain ⟨_, he, _⟩ := ht.split_data hd hdr hL hz hw hu hvd
  obtain ⟨b, B, hb, hlt, _, hb', hB⟩ := two_weights hu hv (he.trans_ne hJ)
  rw [he] at hb' hB
  by_cases hk : b ≤ r-d
  · have hi : d ≤ r-b := by omega
    have hi' : r-b < r := by omega
    obtain ⟨c, hc⟩ := hL.rational _ hi
    have h1 := ht.scalar hd hdr hL hz hw hu hvd hi hi' hc (by omega) hb'
    have h2 := ht.scalar hd hdr hL hz hw hu hvd hi hi' hc (by omega) hB
    rw [ite_eq_left (by omega)] at h1
    rw [ite_eq_right (by omega)] at h2
    exact one_ne_zero (sub_right_injective (h1.symm.trans h2))
  obtain ⟨i, hi, hi', c, hc, hc'⟩ := hL.negative
  have h1 := ht.scalar hd hdr hL hz hw hu hvd hi hi' hc' (by omega) hb'
  rw [ite_eq_right (by omega), sub_zero] at h1
  exact hc.not_ge (h1.symm ▸ Nat.cast_nonneg _)

end StanleyM3.HighCol
