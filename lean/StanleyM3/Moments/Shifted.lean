module
public import StanleyM3.Moments.Rows
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! ## Shifted powers, including the formal logarithm

The truncation comparison uses actual coefficients, starting at degree
zero and including the requested endpoint. The nilpotent calculation takes
place in K⟦X⟧/(X^(L+1)). -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open PowerSeries Finset
open scoped Classical
variable {K ι : Type*} [CommRing K] [Algebra ℚ K] [Fintype ι]
variable {Y Z : ι → K⟦X⟧} {d L r : ℕ}

def through (L : ℕ) (f g : K⟦X⟧) : Prop :=
  ∀ j ≤ L, coeff j f = coeff j g

/-- Among distinct exponents, zero designates the unique optional log row. -/
def seriesRow (Y : ι → K⟦X⟧) (b : ℕ) : K⟦X⟧ :=
  if b = 0 then ∑ i, logOf (Y i) else power Y b

def truncIdeal (K : Type*) [CommRing K] (L : ℕ) : Ideal K⟦X⟧ :=
  Ideal.span {X^(L+1)}

def project (K : Type*) [CommRing K] [Algebra ℚ K] (L : ℕ) :
    K⟦X⟧ →ₐ[ℚ] (K⟦X⟧ ⧸ truncIdeal K L) :=
  Ideal.Quotient.mkₐ ℚ _

theorem through_iff {f g : K⟦X⟧} :
    through L f g ↔ project K L f = project K L g := by
  change _ ↔ Ideal.Quotient.mk (truncIdeal K L) f = Ideal.Quotient.mk (truncIdeal K L) g
  rw [Ideal.Quotient.eq,truncIdeal,Ideal.mem_span_singleton,X_pow_dvd_iff]
  simp only [through,map_sub,sub_eq_zero,Nat.lt_succ_iff]

theorem projected_power_zero (K : Type*) [CommRing K] [Algebra ℚ K] {n : ℕ}
    (h : L < d * n) : (Ideal.span {project K L (X^d)})^n = ⊥ := by
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_eq_bot,← map_pow,← pow_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ h))

theorem projected_mem {f : K⟦X⟧} (L : ℕ) (h : X^d ∣ f-1) :
    project K L (f-1) ∈ Ideal.span {project K L (X^d)} :=
  Ideal.mem_span_singleton.mpr (map_dvd (project K L) h)

/-- Agreement with Mathlib's genuine substitution-based logarithm. -/
theorem project_log {f : K⟦X⟧} (L : ℕ) (h : X ∣ f-1) :
    project K L (logOf f) = logTrunc (L+1) (project K L (f-1)) := by
  have ha := HasSubst.of_constantCoeff_zero' (X_dvd_iff.mp h)
  have hn : (project K L (f-1))^(L+1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd h _))
  have ht : project K L (logOf f) =
      project K L (Polynomial.aeval (f-1) (trunc (L+2) (log K))) := by
    rw [logOf_eq,← coe_substAlgHom ha]
    conv_lhs => rw [eq_X_pow_mul_shift_add_trunc (L+2) (log K)]
    rw [map_add,map_mul,map_pow,substAlgHom_X,substAlgHom_coe,map_add,map_mul,map_pow,
      pow_succ _ (L+1),hn,zero_mul,zero_mul,zero_add]
  rw [ht,Polynomial.aeval_def,eval₂_trunc_eq_sum_range,sum_range_succ',map_add,
    coeff_log,ite_eq_left rfl,map_zero,zero_mul,map_zero,add_zero,map_sum,logTrunc]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_log,ite_eq_right (Nat.succ_ne_zero _),pow_succ _ (j+1),pow_succ _ j,
    mul_assoc,neg_mul_neg,one_mul,mul_one,Nat.cast_succ,map_mul,map_pow,
    ← IsScalarTower.algebraMap_apply ℚ K K⟦X⟧,AlgHom.commutes,Algebra.smul_def]

theorem project_row (L : ℕ) (h : ∀ i, X ∣ Y i - 1) (b : ℕ) :
    project K L (seriesRow Y b) = row (L+1) b (fun i => project K L (Y i - 1)) := by
  by_cases hb : b = 0
  · simp only [seriesRow,row,hb,ite_true,map_sum]
    exact sum_congr rfl fun i _ => project_log L (h i)
  simp only [seriesRow,row,ite_eq_right hb,power,map_sum,map_pow,map_sub,map_one,
    add_sub_cancel]

/-- Shifted powers (Lemma powers). The first branch of hr uses a full
set of rows. The second permits r = ℓ−1 when ℓd > L, or fewer rows
if their next power already vanishes. -/
theorem powers {b : Fin r → ℕ} (hb : Function.Injective b)
    (hd : 0 < d) (hY : ∀ i, X^d ∣ Y i - 1) (hZ : ∀ i, X^d ∣ Z i - 1)
    (hr : Fintype.card ι ≤ r ∨ L < d * (r+1))
    (h : ∀ i, through L (seriesRow Y (b i)) (seriesRow Z (b i)))
    {f : MvPolynomial ι K⟦X⟧} (hf : f.IsSymmetric) :
    through L (MvPolynomial.eval Y f) (MvPolynomial.eval Z f) := by
  let q := project K L
  let x i := q (Y i - 1)
  let y i := q (Z i - 1)
  have hrow (i : Fin r) : row (L+1) (b i) x = row (L+1) (b i) y := by
    have he := through_iff.mp (h i)
    rw [project_row L (fun j => dvd_trans (dvd_pow_self X hd.ne') (hY j)),
      project_row L (fun j => dvd_trans (dvd_pow_self X hd.ne') (hZ j))] at he
    exact he
  have hL : L < d * (L+1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self L)
    (Nat.le_mul_of_pos_left _ hd)
  have he := powers_nilpotent hb (fun i => projected_mem L (hY i))
    (fun i => projected_mem L (hZ i)) (projected_power_zero K hL)
    (hr.imp_right (projected_power_zero K)) hrow (hf.map q.toRingHom)
  apply through_iff.mpr
  change q.toRingHom _ = q.toRingHom _
  rw [MvPolynomial.map_eval,MvPolynomial.map_eval]
  simpa only [Function.comp_def,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_sub,map_one,add_sub_cancel,q] using he

/-- The original formulation with ℓ positive exponents and constant
terms equal to one, without specifying a filtration parameter. -/
theorem powers_full {b : Fin (Fintype.card ι) → ℕ} (hb : Function.Injective b)
    (hp : ∀ i, 0 < b i)
    (hY : ∀ i, constantCoeff (Y i) = 1) (hZ : ∀ i, constantCoeff (Z i) = 1)
    (h : ∀ i, through L (power Y (b i)) (power Z (b i)))
    {f : MvPolynomial ι K⟦X⟧} (hf : f.IsSymmetric) :
    through L (MvPolynomial.eval Y f) (MvPolynomial.eval Z f) := by
  refine powers hb (d := 1) Nat.one_pos ?_ ?_ (.inl le_rfl) ?_ hf
  · intro i
    rw [pow_one,X_dvd_iff,map_sub,map_one,hY,sub_self]
  · intro i
    rw [pow_one,X_dvd_iff,map_sub,map_one,hZ,sub_self]
  intro i
  simpa only [seriesRow,ite_eq_right (hp i).ne'] using h i

/-- The shortened form. A log row, when present, counts as one row. -/
theorem powers_short {b : Fin (Fintype.card ι - 1) → ℕ} (hb : Function.Injective b)
    (hd : 0 < d) (hY : ∀ i, X^d ∣ Y i - 1) (hZ : ∀ i, X^d ∣ Z i - 1)
    (hL : L < Fintype.card ι * d)
    (h : ∀ i, through L (seriesRow Y (b i)) (seriesRow Z (b i)))
    {f : MvPolynomial ι K⟦X⟧} (hf : f.IsSymmetric) :
    through L (MvPolynomial.eval Y f) (MvPolynomial.eval Z f) := by
  refine powers hb hd hY hZ (.inr ?_) h hf
  rw [Nat.mul_comm]
  exact hL.trans_le (Nat.mul_le_mul_right _ (by omega))

end StanleyM3.Moments
