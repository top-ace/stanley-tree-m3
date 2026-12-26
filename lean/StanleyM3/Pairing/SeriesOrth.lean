module
public import StanleyM3.Pairing.Orth
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! The orthogonal column lemma with an arbitrary series in every slot. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path Finset
variable {a m s k i j n : ℕ} {l h u : Multiset RTree}
open scoped Classical

def toSeries (P : R) : PowerSeries Fr := ↑((wt P).map emb)

theorem toSeries_coeff (P : R) (j : ℕ) :
    PowerSeries.coeff j (toSeries P) = emb (layer P j) := by
  rw [toSeries,Polynomial.coeff_coe,coeff_map];rfl

theorem toSeries_mul (P Q : R) : toSeries (P*Q)=toSeries P*toSeries Q := by
  rw [toSeries,toSeries,toSeries,map_mul,Polynomial.map_mul,Polynomial.coe_mul]

theorem toSeries_unit (x : RTree) : PowerSeries.constantCoeff (toSeries x.Q) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,toSeries_coeff,(bounds x).2,map_one]
  exact one_ne_zero

theorem toSeries_inverse (x : RTree) (hi : i<n) :
    PowerSeries.coeff i (toSeries x.Q)⁻¹ = emb (layer (invPoly n x) i) := by
  have hh : PowerSeries.X^n ∣ toSeries (invPoly n x*x.Q)-1 := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub,toSeries_coeff,inv_identity n x j hj,sub_eq_zero]
    have he : toSeries 1 = 1 := by simp [toSeries]
    rw [← toSeries_coeff 1 j,he]
  rw [toSeries_mul,← PowerSeries.inv_mul_cancel _ (toSeries_unit x),← sub_mul,
    (PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (toSeries_unit x))).dvd_mul_right] at hh
  have h₁ := PowerSeries.X_pow_dvd_iff.mp hh i hi
  rw [map_sub,toSeries_coeff,sub_eq_zero] at h₁
  exact h₁.symm


def seriesLevel (U : Slot m → PowerSeries Fr) (j : ℕ) : Vec Fr m :=
  fun p => PowerSeries.coeff j (U p)

def Deck.inverseSeries (D : Deck m l h) (p : Slot m) := (toSeries (D.tree p).Q)⁻¹

theorem seriesLevel_mul (U V : Slot m → PowerSeries Fr) (j : ℕ) :
    seriesLevel (U*V) j =
      ∑ p ∈ antidiagonal j, seriesLevel U p.1*seriesLevel V p.2 := by
  funext v
  simp only [seriesLevel,Pi.mul_apply,PowerSeries.coeff_mul,Finset.sum_apply]

theorem Deck.series_inverse (D : Deck m l h) (hi : i < n) :
    seriesLevel D.inverseSeries i = D.level (invPoly n) i := by
  funext v
  exact toSeries_inverse _ hi

variable (w : Unmatched a 3 s k l h u) (D : Deck 3 l h)
variable (R₀ : Slot 3 → PowerSeries Fr)
include w

theorem Unmatched.series_plane
    (hl : ∀ v < n, seriesLevel R₀ v=0)
    (h₀ : ∀ v, contrast Fr 3 (seriesLevel R₀ v)=0)
    (ht : form Fr 3 (D.col (label k)) (seriesLevel R₀ n)=0)
    (hs : form Fr 3 (seriesLevel R₀ n) (seriesLevel R₀ n)=0)
    (hn : seriesLevel R₀ n ∉ affineLine (D.col (label k)))
    (hp : ∀ v, n ≤ v → v < n+k →
      seriesLevel R₀ v ∈ affinePlane (D.col (label k)) (seriesLevel R₀ n))
    (hY : ∀ v < n+2*k, contrast Fr 3 (seriesLevel (R₀*D.inverseSeries) v)=0)
    (hi : i < 2*k) :
    D.level (invPoly (a+k)) i ∈ affinePlane (D.col (label k)) (seriesLevel R₀ n) := by
  have hv := w.plane_ready D (h₀ n) ht hs
  have ha := w.short
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply orth_plane (D.apart w) hv hn (D.contrast_zero w.inverse_sum (by omega))
      (D.label_zero w.inverse_theta (by omega))
    have he := hY (n+i) (by omega)
    rw [seriesLevel_mul,map_sum,sum_eq_single_of_mem (n,i) (by simp)] at he
    · simpa only [form_apply,D.series_inverse (n:=a+k) (i:=i) (by omega)] using he
    rintro ⟨v,j⟩ hj hne
    simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at hj hne
    change contrast Fr 3 (seriesLevel R₀ v * seriesLevel D.inverseSeries j) = 0
    by_cases h : v < n
    · rw [hl v h,zero_mul,map_zero]
    rw [D.series_inverse (n:=a+k) (by omega)]
    by_cases hh : v < n+k
    · exact hv.plane le_rfl (hp v (by omega) hh) (ih j (by omega) (by omega))
    obtain ⟨c,hc⟩ := w.inverse_common D (i:=j) (by omega)
    rw [hc,mul_smul_comm,mul_one,map_smul,h₀,smul_zero]

/-- Orthogonality for an infinite series of rational-function columns.
The terms in the two copies of Fin 3 need not come from tree data. -/
theorem orth_series
    (hl : ∀ v < n, seriesLevel R₀ v=0)
    (h₀ : ∀ v, contrast Fr 3 (seriesLevel R₀ v)=0)
    (ht : form Fr 3 (D.col (label k)) (seriesLevel R₀ n)=0)
    (hs : form Fr 3 (seriesLevel R₀ n) (seriesLevel R₀ n)=0)
    (hp : ∀ v, n ≤ v → v < n+k →
      seriesLevel R₀ v ∈ affinePlane (D.col (label k)) (seriesLevel R₀ n))
    (hY : ∀ v < n+2*k, contrast Fr 3 (seriesLevel (R₀*D.inverseSeries) v)=0) :
    seriesLevel R₀ n ∈ affineLine (D.col (label k)) := by
  by_contra hn
  have hv := w.plane_ready D (h₀ n) ht hs
  have hb := fun i (hi : i < 2*k) =>
    w.inverse_back D (base_plane _ _) (fun _ hj =>
      w.series_plane D R₀ hl h₀ ht hs hn hp hY hj) hi
  have he := w.orthsum D
  rw [sum_eq_zero] at he
  · exact mul_ne_zero (neg_ne_zero.mpr (two_ne_zero : (2:Fr) ≠ 0)) (emb_ne w.nonzero) he.symm
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := mem_Ico.mp ht
  exact hv.plane le_rfl (hb _ (by omega)) (hb _ (by omega))

end StanleyM3.Pairing
