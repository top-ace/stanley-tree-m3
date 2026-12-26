module
public import StanleyM3.Three.Types

/-! A determinant vanishing modulo the segment order would force
all inverse profile coefficients onto a line, violating HFT. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open HFT.Profiles
variable {z : RTree}

theorem reciprocal_det {S : Type} [CommRing S] {U V W A B F U' V' W' : S}
    (hu : U*U' = 1) (hv : V*V' = 1) (hw : W*W' = 1) :
    det U V W (A*U) (B*V) (F*W) * (U'*V'*W') =
      (A-F)*(V'-U') + (B-A)*(W'-U') := by
  rw [show det U V W (A*U) (B*V) (F*W) * (U'*V'*W') =
    (F-B)*(V*V')*(W*W')*U' + (A-F)*(U*U')*(W*W')*V' +
      (B-A)*(U*U')*(V*V')*W' by unfold det; ring,hu,hv,hw]
  ring

def inverseRow (x : RTree) := (↑(wt x.P) : PowerSeries R).invOfUnit 1

theorem inverse_relation (hd : X^d ∣ det (wt x.P) (wt y.P) (wt z.P)
    (C A*wt x.P) (C B*wt y.P) (C F*wt z.P)) (hi : i < d) :
    (A-F) * (PowerSeries.coeff i (inverseRow y) - PowerSeries.coeff i (inverseRow x)) +
    (B-A) * (PowerSeries.coeff i (inverseRow z) - PowerSeries.coeff i (inverseRow x)) = 0 := by
  let M := det (wt x.P) (wt y.P) (wt z.P) (C A*wt x.P) (C B*wt y.P) (C F*wt z.P)
  have hv : PowerSeries.X^d ∣ (M : PowerSeries R) := by
    obtain ⟨T,hT⟩ := hd
    exact ⟨(T : PowerSeries R),by rw [show M = _ from hT,coe_mul,coe_pow,coe_X]⟩
  have he := dvd_mul_of_dvd_left hv (inverseRow x * inverseRow y * inverseRow z)
  have hm :
      (M : PowerSeries R) * (inverseRow x * inverseRow y * inverseRow z) =
      PowerSeries.C (A-F)*(inverseRow y-inverseRow x) +
        PowerSeries.C (B-A)*(inverseRow z-inverseRow x) := by
    unfold M
    simp only [det,coe_sub,coe_mul,coe_C,map_sub]
    exact reciprocal_det (series_unit x) (series_unit y) (series_unit z)
  rw [hm] at he
  have hh := PowerSeries.X_pow_dvd_iff.mp he i hi
  rwa [map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,map_sub,map_sub] at hh

theorem inverse_obstruction (hx : x.order = d) (hy : y.order = d) (hz : z.order = d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hn : ¬(A = F ∧ B = F))
    (hd : X^d ∣ det (wt x.P) (wt y.P) (wt z.P) (C A*wt x.P) (C B*wt y.P) (C F*wt z.P)) :
    False := by
  obtain ⟨i,j,he⟩ := nonzero_minor true hxy hxz hyz (hx.trans hy.symm) (hx.trans hz.symm)
  apply he
  apply HFT.IntegralTree.injective
  simp only [map_mul,map_sub,embed_entries]
  have hi := inverse_relation hd (i.2.2.trans_eq hx)
  have hj := inverse_relation hd (j.2.2.trans_eq hx)
  let P := fun t => PowerSeries.coeff t (inverseRow y) - PowerSeries.coeff t (inverseRow x)
  let Q := fun t => PowerSeries.coeff t (inverseRow z) - PowerSeries.coeff t (inverseRow x)
  change P i * Q j = Q i * P j
  change (A-F) * P i + (B-A) * Q i = 0 at hi
  change (A-F) * P j + (B-A) * Q j = 0 at hj
  by_cases h : A = F
  · apply mul_left_cancel₀ (sub_ne_zero.mpr (show B ≠ A from fun e => hn ⟨h,e.trans h⟩))
    linear_combination P i * hj - P j * hi
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination Q j * hi - Q i * hj

end StanleyM3.Three

