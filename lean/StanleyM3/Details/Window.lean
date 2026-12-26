module
public import StanleyM3.M3.BookSignal
public import Mathlib.RingTheory.PowerSeries.Basic

/-! ## Evaluation in an arbitrary original weight interval

The cost variable is the inner polynomial variable, and the free
variable of weight a is the outer one. No tree hypotheses occur here.
A weight-preserving change may retain any number of free variables.
The value of the outer variable can have an infinite power-series tail. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Details
open Polynomial M3

variable {a i j k w : ℕ} {B : ℤ} {F : R} {φ : R →ₐ[ℚ] R[X]}
variable {D : R[X][X]} {z : PowerSeries R}

/-- Original weights in the half-open interval (B,B+a]. -/
def InWindow (B : ℤ) (a : ℕ) (F : R) : Prop :=
  ∀ i, layer F i ≠ 0 → B < i ∧ (i : ℤ) ≤ B+a

/-- The free variable is separated before the cost assignment. -/
def markedCost (a : ℕ) (F : R) (φ : R →ₐ[ℚ] R[X]) :=
  (mark a F).map φ.toRingHom

theorem InWindow.column (h : InWindow B a F) (g : Graded φ)
    (hn : layer (((markedCost a F φ).coeff j).coeff w) i ≠ 0) :
    B < ((i+a*j:ℕ):ℤ) ∧ ((i+a*j:ℕ):ℤ) ≤ B+a := by
  apply h
  intro he
  apply hn
  rw [markedCost,coeff_map]
  change layer ((φ _).coeff w) i = 0
  rw [g.comm,layer_coeff,he,map_zero,coeff_zero,map_zero,coeff_zero]

theorem InWindow.unique (h : InWindow B a F) (g : Graded φ)
    (hj : layer (((markedCost a F φ).coeff j).coeff w) i ≠ 0)
    (hk : layer (((markedCost a F φ).coeff k).coeff w) i ≠ 0) : j = k := by
  have ej := h.column g hj
  have ek := h.column g hk
  rcases lt_trichotomy j k with hl|he|hl
  · have hh := Nat.mul_le_mul_left a hl
    rw [Nat.mul_succ] at hh
    omega
  · exact he
  have hh := Nat.mul_le_mul_left a hl
  rw [Nat.mul_succ] at hh
  omega

/-- The first nonzero cost coefficient of a bivariate polynomial. -/
def FirstCost (D : R[X][X]) (w : ℕ) : Prop :=
  (∀ j v, v < w → (D.coeff j).coeff v = 0) ∧ ∃ j, (D.coeff j).coeff w ≠ 0

theorem firstCost_exists (hd : D ≠ 0) : ∃ w, FirstCost D w := by
  classical
  have he : ∃ w j, (D.coeff j).coeff w ≠ 0 := by
    by_contra! bad
    exact hd (by ext i j; rw [coeff_zero,coeff_zero,bad j i])
  exact ⟨Nat.find he,fun j v hv => by_contra fun hn =>
    hv.not_ge (Nat.find_min' he ⟨j,hn⟩), Nat.find_spec he⟩

theorem InWindow.polynomial (h : InWindow B a F) (g : Graded φ)
    (hw : FirstCost (markedCost a F φ) w) {y : R[X]} (hy : layer (y.coeff 0) 0 ≠ 0) :
    ((markedCost a F φ).eval y).coeff w ≠ 0 := by
  classical
  let C₀ := markedCost a F φ
  have he : ∃ i j, layer ((C₀.coeff j).coeff w) i ≠ 0 := by
    obtain ⟨j,hj⟩ := hw.2
    exact ⟨_,j,(starts hj).2⟩
  let i := Nat.find he
  obtain ⟨j,hj⟩ := Nat.find_spec he
  have low (b d) (hd : d < i) : layer ((C₀.coeff b).coeff w) d = 0 :=
    by_contra fun hn => hd.not_ge (Nat.find_min' he ⟨b,hn⟩)
  have hj' : j < C₀.natDegree+1 := by
    by_contra! hle
    rw [coeff_eq_zero_of_natDegree_lt (show C₀.natDegree < j by omega),coeff_zero] at hj
    simp [layer] at hj
  intro hz
  have hu := initial_eval C₀ y w i hw.1 low
  rw [show (C₀.eval y).coeff w = 0 from hz,
    Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj')] at hu
  · exact mul_ne_zero hj (pow_ne_zero _ hy) (hu.symm.trans (by simp [layer]))
  intro b _ hb
  exact mul_eq_zero_of_left (by_contra fun hn => hb (h.unique g hn hj)) _

def seriesEval (D : R[X][X]) (z : PowerSeries R) : PowerSeries R :=
  D.eval₂ Polynomial.coeToPowerSeries.ringHom z

theorem series_edge (f : R[X]) (hf : ∀ v < w, f.coeff v = 0) (y : PowerSeries R) :
    PowerSeries.coeff w ((↑f : PowerSeries R)*y) =
      f.coeff w * PowerSeries.constantCoeff y := by
  rw [PowerSeries.coeff_mul,Finset.sum_eq_single_of_mem (w,0) (by simp)]
  · rw [Polynomial.coeff_coe,PowerSeries.coeff_zero_eq_constantCoeff]
  rintro ⟨u,v⟩ huv he
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at huv he
  rw [Polynomial.coeff_coe,hf _ (by omega),zero_mul]

theorem series_initial (hw : ∀ j v, v < w → (D.coeff j).coeff v = 0)
    (z : PowerSeries R) :
    PowerSeries.coeff w (seriesEval D z) =
      (D.eval (C (PowerSeries.constantCoeff z))).coeff w := by
  rw [seriesEval,eval₂_eq_sum_range,map_sum,eval_eq_sum_range,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  change PowerSeries.coeff w ((↑(D.coeff i) : PowerSeries R) * z^i) = _
  rw [series_edge _ (hw i),map_pow,← map_pow C,coeff_mul_C]

theorem FirstCost.below (hw : FirstCost D w) (z : PowerSeries R) (i : ℕ) (hi : i < w) :
    PowerSeries.coeff i (seriesEval D z) = 0 := by
  rw [series_initial (fun j _ hv => hw.1 j _ (hv.trans hi))]
  exact X_pow_dvd_iff.mp (dvd_eval (fun j => X_pow_dvd_iff.mpr (hw.1 j)) _) _ hi

/-- Any first cost coefficient survives a root whose constant term
has nonzero original weight-zero layer. -/
theorem InWindow.initial (h : InWindow B a F) (g : Graded φ)
    (hw : FirstCost (markedCost a F φ) w)
    (hz : layer (PowerSeries.constantCoeff z) 0 ≠ 0) :
    PowerSeries.coeff w (seriesEval (markedCost a F φ) z) ≠ 0 := by
  rw [series_initial hw.1]
  exact h.polynomial g hw (by rwa [coeff_C_zero])

theorem inject_graded (h : InWindow B a F) (g : Graded φ) (hne : markedCost a F φ ≠ 0) :
    ∃ w, FirstCost (markedCost a F φ) w ∧
      ∀ z : PowerSeries R, layer (PowerSeries.constantCoeff z) 0 ≠ 0 →
        (∀ i < w, PowerSeries.coeff i (seriesEval (markedCost a F φ) z) = 0) ∧
        PowerSeries.coeff w (seriesEval (markedCost a F φ) z) ≠ 0 := by
  obtain ⟨w,hw⟩ := firstCost_exists hne
  exact ⟨w,hw,fun z hz => ⟨hw.below z,h.initial g hw hz⟩⟩

variable {d : ℕ → ℕ} {S : Finset ℕ} {e : ℕ → R}

/-- A weight-preserving substitution leaves the original interval intact. -/
theorem InWindow.substitution (h : InWindow B a F) {χ : R →ₐ[ℚ] R}
    (hc : ∀ i, Pure i (χ (p i))) : InWindow B a (χ F) := by
  have hh (A : R) : wt (χ A) = (wt A).map χ.toRingHom := by
    induction A using MvPolynomial.induction_on with
    | C c => simp [wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
    | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add,Polynomial.map_add]
    | mul_X A i ih =>
      rw [map_mul,map_mul,ih,hc i,map_mul,wt_p,Polynomial.map_mul,Polynomial.map_mul,
        Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]; rfl
  intro i hi
  apply h
  intro hz
  apply hi
  rw [layer,hh,coeff_map,show (wt F).coeff i = 0 from hz,map_zero]

theorem cost_start (hf : F ≠ 0) (d : ℕ → ℕ) :
    ∃ w, (∀ i < w, part d i F = 0) ∧ part d w F ≠ 0 := by
  classical
  have he : ∃ i, part d i F ≠ 0 := by
    by_contra! hz
    exact nonzero_cost d hf (AddMonoidAlgebra.ext <| Finsupp.ext fun i => (hz i).trans (coeff_zero i).symm)
  exact ⟨Nat.find he,fun i hi => by_contra fun hn =>
    hi.not_ge (Nat.find_min' he hn),Nat.find_spec he⟩

theorem marked_start (hd : d a = 0) (hl : ∀ i < w, part d i F = 0)
    (hn : part d w F ≠ 0) : FirstCost (markedCost a F (cost d)) w := by
  have he (j i : ℕ) : ((markedCost a F (cost d)).coeff j).coeff i =
      (mark a (part d i F)).coeff j := by
    rw [markedCost,coeff_map,mark_part hd]; rfl
  constructor
  · intro j i hi
    rw [he,hl i hi,map_zero,coeff_zero]
  by_contra! hz
  apply hn
  apply mark_inj a
  ext j
  rw [← he,hz,coeff_zero]

theorem free_root (hs : ∀ i ∈ S, 0 < i) (e : ℕ → R) :
    layer (-1 - ∑ i ∈ S, e i * p i) 0 ≠ 0 := by
  have h (i) (hi : i ∈ S) : (wt (e i * p i)).coeff 0 = 0 := by
    change layer _ _ = 0
    rw [layer_mul_p,ite_eq_right (not_le.mpr (hs i hi))]
  rw [layer,map_sub,map_neg,map_one,coeff_sub,coeff_neg,coeff_one,ite_eq_left rfl,
    map_sum,finsetSum_coeff,Finset.sum_eq_zero h,sub_zero]
  exact neg_ne_zero.mpr one_ne_zero

/-- The first coefficient survives every series with the stated initial
value. The costs off the distinguished free variable can be arbitrary,
so both positive costs and further free marks are allowed. -/
theorem inject (h : InWindow B a F) (hf : F ≠ 0) (hd : d a = 0) :
    ∃ w, (∀ i < w, part d i F = 0) ∧ part d w F ≠ 0 ∧
      ∀ (S : Finset ℕ), (∀ i ∈ S, 0 < i) → ∀ (e : ℕ → R) (z : PowerSeries R),
        PowerSeries.constantCoeff z = -1 - ∑ i ∈ S, e i * p i →
        (∀ i < w, PowerSeries.coeff i (seriesEval (markedCost a F (cost d)) z) = 0) ∧
        PowerSeries.coeff w (seriesEval (markedCost a F (cost d)) z) ≠ 0 := by
  obtain ⟨w,hl,hn⟩ := cost_start hf d
  have hw := marked_start hd hl hn
  refine ⟨w,hl,hn,fun S hs e z hz => ⟨hw.below z,h.initial (cost_graded d) hw ?_⟩⟩
  rw [hz]
  exact free_root hs e

/-- The same test after a possibly noninjective weight-preserving
substitution. Only its value on the given polynomial must be nonzero. -/
theorem inject_substitution (h : InWindow B a F) {χ : R →ₐ[ℚ] R}
    (hc : ∀ i, Pure i (χ (p i))) (hf : χ F ≠ 0) (hd : d a = 0)
    (hs : ∀ i ∈ S, 0 < i)
    (hz : PowerSeries.constantCoeff z = -1 - ∑ i ∈ S, e i * p i) :
    ∃ w, (∀ i < w, part d i (χ F) = 0) ∧ part d w (χ F) ≠ 0 ∧
      (∀ i < w, PowerSeries.coeff i (seriesEval (markedCost a (χ F) (cost d)) z) = 0) ∧
      PowerSeries.coeff w (seriesEval (markedCost a (χ F) (cost d)) z) ≠ 0 := by
  obtain ⟨w,hl,hn,hw⟩ := inject (h.substitution hc) hf hd
  exact ⟨w,hl,hn,hw S hs e z hz⟩

end StanleyM3.Details
