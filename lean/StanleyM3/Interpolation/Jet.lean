module
public import StanleyM3.Interpolation.Integral

@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {F : Type*} [Field F]
variable {x d : Fin m → PowerSeries F} {H P Q : (PowerSeries F)[X]} {a : F}

abbrev jetIdeal (F : Type*) [Field F] (n : ℕ) :=
  Ideal.span ({t F ^ n} : Set (PowerSeries F))

abbrev Jet (F : Type*) [Field F] (n : ℕ) := PowerSeries F ⧸ jetIdeal F n

abbrev jet (F : Type*) [Field F] (n : ℕ) : PowerSeries F →+* Jet F n :=
  Ideal.Quotient.mk (jetIdeal F n)

theorem jet_ne (F : Type*) [Field F] (hn : 0<n) : Nontrivial (Jet F n) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  rw [jetIdeal,Ne,Ideal.span_singleton_eq_top,PowerSeries.isUnit_iff_constantCoeff,
    map_pow,red_t,zero_pow hn.ne']
  exact not_isUnit_zero

theorem jet_zero (x : PowerSeries F) (n : ℕ) : jet F n x = 0 ↔ t F^n ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem jet_poly_zero (P : (PowerSeries F)[X]) (n : ℕ) :
    P.map (jet F n) = 0 ↔ C (t F^n) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    rw [← jet_zero,← coeff_map,h,coeff_zero]
  intro h
  ext i
  rw [coeff_map,coeff_zero,jet_zero]
  exact h i

theorem degree_jet (P : (PowerSeries F)[X]) (n b : ℕ) :
    (P.map (jet F n)).natDegree ≤ b ↔ ∀ j, b < j → t F^n ∣ P.coeff j := by
  simp only [natDegree_le_iff_coeff_eq_zero,coeff_map,jet_zero]

theorem unit_jet {p : PowerSeries F} (h : red F p ≠ 0) :
    IsUnit (jet F n p) :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)).map _


theorem split_jet (h : (P.map (jet F n)).natDegree ≤ b) :
    ∃ U V : (PowerSeries F)[X], U.natDegree ≤ b ∧ P = U + C (t F^n)*V := by
  let U := ∑ j ∈ range (b+1),C (P.coeff j)*X^j
  have hu : U.natDegree ≤ b := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le ..).trans ?_
    rw [natDegree_X_pow];exact Nat.le_of_lt_succ (mem_range.mp hj)
  have he : (P-U).map (jet F n) = 0 := by
    rw [Polynomial.map_sub,sub_eq_zero]
    conv_lhs => rw [(P.map (jet F n)).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h)]
    simp only [U,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,coeff_map]
  obtain ⟨V,hV⟩ := (jet_poly_zero _ _).mp he
  exact ⟨U,V,hu,by rw [← hV,add_sub_cancel]⟩

theorem diff_unit (F : Type*) [Field F] [CharZero F] (hl : l+1 < m) (n : ℕ) :
    IsUnit ((m : Jet F n) - (l+1 : Jet F n)) := by
  have hh : red F ((m : PowerSeries F) - (l+1 : PowerSeries F)) ≠ 0 := by
    rw [map_sub,map_natCast,map_add,map_natCast,map_one,← Nat.cast_succ]
    exact sub_ne_zero.mpr (fun he => hl.ne' (Nat.cast_injective he))
  simpa only [map_sub,map_natCast,map_add,map_one] using unit_jet (n:=n) hh


/-- Triangular inversion over the entire truncated power series ring. -/
theorem degree_from_jet [CharZero F] (hn : 0<n) (x : Fin m → Jet F n)
    {a : Jet F n} {p : (Jet F n)[X]} (ha : IsUnit a) (hp : p.natDegree < m)
    (h : ∀ l, b ≤ l → (action x (C a) p).coeff l = 0) : p.natDegree ≤ b := by
  let _ := jet_ne F hn
  by_contra! hb
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show p.natDegree ≠ 0 by omega)
  have hz := h l (by omega)
  rw [action_const x _ hp,coeff_C_mul,diff_top x (n:=l) hl.le,ha.mul_right_eq_zero,
    (diff_unit F (show l+1<m by omega) n).mul_right_eq_zero,← Nat.succ_eq_add_one,← hl] at hz
  have hP : p ≠ 0 := by intro he;rw [he,natDegree_zero] at hb;omega
  exact leadingCoeff_ne_zero.mpr hP hz

theorem high_coefficients [CharZero F] {z : PowerSeries F} (hn : 0<n)
    (hp : P.natDegree < m) (hz : red F z ≠ 0) (hh : H.map (jet F n) = C (jet F n z))
    (hv : ∀ l,b ≤ l → t F^n ∣ (action x H P).coeff l) :
    (P.map (jet F n)).natDegree ≤ b := by
  apply degree_from_jet hn (fun i => jet F n (x i)) (unit_jet hz) (natDegree_map_le.trans_lt hp)
  intro l hl
  rw [← hh,← map_action,coeff_map,jet_zero]
  exact hv l hl

end StanleyM3.Interpolation
