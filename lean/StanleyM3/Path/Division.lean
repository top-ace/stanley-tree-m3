module
public import StanleyM3.Path.Marked
public import StanleyM3.HFT.SeriesInverse

/-! Coefficients of the formal quotient by an off-path product.
Only indices up to the requested weight enter the finite formula. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree M3 Finset HFT.Profiles
open scoped Classical

variable {x y : RTree} {f g c : R} {i j d n L : ℕ}

def invLayer (c : R) (i : ℕ) : R := invSeq (layer c) i

def quotient (f c : R) (i : ℕ) : R :=
  ∑ h ∈ range (i+1), invLayer c (i-h) * layer f h

theorem invLayer_pure (c : R) (i : ℕ) : Pure i (invLayer c i) :=
  inv_pure _ (layer_pure c) i

theorem invLayer_zero (c : R) : invLayer c 0 = 1 := by
  rw [invLayer, inv_rec, ite_eq_left rfl]

theorem quotient_zero (x : RTree) (c : R) : quotient x.P c 0 = 1 := by
  simp [quotient, invLayer_zero, P_zero]

theorem quotient_congr (h : Agree n f g) (c : R) (hi : i < n) :
    quotient f c i = quotient g c i := by
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [h k (by omega)]

theorem quotient_series (f c : R) (i : ℕ) :
    quotient f c i = PowerSeries.coeff i
      ((wt f : PowerSeries R) * (wt c : PowerSeries R).invOfUnit 1) := by
  have h : PowerSeries.mk (layer c) = (wt c : PowerSeries R) := by
    ext n
    rw [PowerSeries.coeff_mk, Polynomial.coeff_coe]
    rfl
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro k _
  rw [invLayer, invSeq, h, Polynomial.coeff_coe, mul_comm]
  rfl

theorem quotient_mul (f : R) (hc : layer c 0 = 1) (i : ℕ) :
    quotient (c * f) c i = layer f i := by
  have h : PowerSeries.constantCoeff (wt c : PowerSeries R) = ↑(1 : Rˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact hc
  rw [quotient_series, mul_comm c, map_mul wt, Polynomial.coe_mul, mul_assoc,
    PowerSeries.mul_invOfUnit _ _ h, mul_one, Polynomial.coeff_coe]
  rfl

theorem divide_path (hd : Present x d) (hi : i < x.order - d) :
    quotient x.P (product x d) i = layer (lower x d).P i :=
  (quotient_congr (remove_path hd) _ hi).trans (quotient_mul _ (product_zero ..) _)

def term (x : RTree) (j d : ℕ) : R :=
  if Present x d then (upper x d).Q * quotient x.P (product x d) (j-d) else 0

theorem term_eq_piece (hd : d ≤ j) (hj : j < x.order) :
    term x j d = piece Q x j d := by
  rw [term, piece]
  split
  · next h => rw [divide_path h (by omega)]
  rfl

/-- The marked coefficient is the original layer plus the contributions
of the earlier and current positions, omitting the absent positions. -/
theorem markpath (x : RTree) (hj : 2*j < x.order) :
    E x j = layer x.P j + ∑ d ∈ Icc 1 j, term x j d := by
  rw [marked_lower x hj]
  congr 1
  exact sum_congr rfl fun _ hd => (term_eq_piece (mem_Icc.mp hd).2 (by omega)).symm

theorem current_term (x : RTree) (j : ℕ) :
    term x j j = if Present x j then (upper x j).Q else 0 := by
  simp [term, quotient_zero]

theorem SameThrough.term_eq (h : SameThrough x y L)
    (hd : d ≤ L) (hp : 0 < d) (hdj : d ≤ j) (hb : 2*d ≤ x.order) (he : Agree j x.P y.P) :
    term x j d = term y j d := by
  by_cases hx : Present x d
  · rw [term, term, ite_eq_left hx, ite_eq_left ((h.present d hd).mp hx),
      h.upper d hd hp hx, h.product_eq hd hb, quotient_congr he _ (by omega)]
  rw [term, term, ite_eq_right hx, ite_eq_right (mt (h.present d hd).mpr hx)]

def earlier (x : RTree) (j : ℕ) : R := ∑ d ∈ Ico 1 j, term x j d

theorem firstmark (x : RTree) (hp : 0 < j) (hj : 2*j < x.order) :
    E x j = earlier x j + layer x.P j + if Present x j then (upper x j).Q else 0 := by
  rw [markpath x hj, ← add_sum_erase _ _ (mem_Icc.mpr ⟨hp, le_rfl⟩), current_term]
  have hs : (Icc 1 j).erase j = Ico 1 j := by
    ext d
    rw [mem_erase, mem_Icc, mem_Ico]
    omega
  rw [hs, earlier]
  ring

theorem SameThrough.earlier_eq (h : SameThrough x y (j-1))
    (hj : 2*j < x.order) (he : Agree j x.P y.P) : earlier x j = earlier y j := by
  apply sum_congr rfl
  intro d hd
  obtain ⟨hp, hl⟩ := mem_Ico.mp hd
  exact h.term_eq (by omega) hp hl.le (by omega) he

end StanleyM3.Path
