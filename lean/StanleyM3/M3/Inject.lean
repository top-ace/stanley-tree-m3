module
public import StanleyM3.M3.Columns

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

def Graded (φ : R →ₐ[ℚ] R[X]) := ∀ i j, Pure i ((φ (p i)).coeff j)

variable {φ : R →ₐ[ℚ] R[X]}

theorem split_pure (h : Pure n A) (B : R) (i : ℕ) :
    layer (B*A) i = if n ≤ i then layer B (i-n)*A else 0 := by
  rw [layer,map_mul,h,← mul_assoc,coeff_mul_X_pow',coeff_mul_C];rfl

theorem Graded.comm (h : Graded φ) (F : R) (w i : ℕ) :
    layer ((φ F).coeff w) i = (φ (layer F i)).coeff w := by
  induction F using MvPolynomial.induction_on generalizing i w with
  | C a =>
    cases i <;> cases w <;> simp [layer,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    rw [map_add,coeff_add,Connected.layer_add,hf,hg,Connected.layer_add,map_add,coeff_add]
  | mul_X F k ih =>
    rw [map_mul,coeff_mul,layer_mul_p]
    rw [layer,map_sum,finsetSum_coeff]
    split
    · rw [map_mul,coeff_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      change layer ((φ F).coeff b.1 * (φ (p k)).coeff b.2) i = _
      rw [split_pure (h k b.2),ite_eq_left (by assumption),ih]
    rw [map_zero,coeff_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    change layer ((φ F).coeff b.1 * (φ (p k)).coeff b.2) i = _
    rw [split_pure (h k b.2),ite_eq_right (by assumption)]

theorem Pair.original (q : Pair a m s l h u v)
    (e : layer (col a l h u v j) i ≠ 0) :
    (m-1)*a+s < j*a+i ∧ j*a+i ≤ m*a+s := by
  constructor
  · exact lt_of_not_ge fun he => e (layers_agree (q.col_low j) (by rw [mul_comm a];omega))
  exact le_of_not_gt fun hh => e (q.col_high (by rw [mul_comm a,add_comm i];exact hh))

theorem Pair.unique_column (q : Pair a m s l h u v)
    (ej : layer (col a l h u v j) i ≠ 0)
    (ek : layer (col a l h u v k) i ≠ 0) : j = k := by
  have e : (m-1)*a+a=m*a := by
    rw [← Nat.succ_mul,show (m-1).succ=m by have := q.three;omega]
  have hj := q.original ej
  have hk := q.original ek
  rcases lt_trichotomy j k with h|h|h
  · have := Nat.mul_le_mul_right a h
    rw [Nat.succ_mul] at this
    omega
  · exact h
  have := Nat.mul_le_mul_right a h
  rw [Nat.succ_mul] at this
  omega

abbrev transformed (a : ℕ) (l h u v : Multiset RTree) (φ : R →ₐ[ℚ] R[X]) :=
  (mark a (delta l h u v)).map φ.toRingHom

theorem transformed_coeff (a : ℕ) (l h u v : Multiset RTree) (φ : R →ₐ[ℚ] R[X]) (i : ℕ) :
    (transformed a l h u v φ).coeff i = φ (col a l h u v i) := coeff_map _ _

theorem Pair.no_cancel (q : Pair a m s l h u v) (hφ : Graded φ)
    (hj : ((transformed a l h u v φ).coeff j).coeff k ≠ 0) :
    ((transformed a l h u v φ).eval (-1)).coeff k ≠ 0 := by
  classical
  let D := transformed a l h u v φ
  have hn : j < D.natDegree+1 := Nat.lt_succ_of_le
    (le_natDegree_of_ne_zero (fun e => hj (by rw [show (transformed a l h u v φ).coeff j = 0 from e,coeff_zero])))
  obtain ⟨i,hi⟩ := (show ∃ i, layer ((D.coeff j).coeff k) i ≠ 0 from
    ⟨first _,(starts hj).2⟩)
  have back (b : ℕ) (hb : layer ((D.coeff b).coeff k) i ≠ 0) :
      layer (col a l h u v b) i ≠ 0 := by
    intro e
    apply hb
    rw [show D.coeff b = _ from transformed_coeff ..,hφ.comm,e,map_zero,coeff_zero]
  intro bad
  change (D.eval (-1)).coeff k = 0 at bad
  have hv := congrArg (fun F => layer F i) bad
  rw [eval_eq_sum_range' (Nat.lt_succ_self D.natDegree),finsetSum_coeff] at hv
  unfold layer at hv
  rw [map_sum,finsetSum_coeff,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hn),
    map_zero,coeff_zero] at hv
  · rcases neg_one_pow_eq_or (R[X]) j with e|e
    · rw [e,mul_one] at hv;exact hi hv
    rw [e,mul_neg_one,coeff_neg,map_neg,coeff_neg,neg_eq_zero] at hv
    exact hi hv
  intro b _ e
  have hz : layer ((D.coeff b).coeff k) i = 0 :=
    Classical.byContradiction fun h => e (q.unique_column (back b h) (back j hi))
  rcases neg_one_pow_eq_or (R[X]) b with g|g
  · rw [g,mul_one];exact hz
  rw [g,mul_neg_one,coeff_neg,map_neg,coeff_neg,neg_eq_zero]
  exact hz


theorem Pair.inject_graded (q : Pair a m s l h u v) (hφ : Graded φ)
    (hne : transformed a l h u v φ ≠ 0) :
    ∃ w : ℕ, (∀ j, X^w ∣ (transformed a l h u v φ).coeff j) ∧
      ((transformed a l h u v φ).eval (-1)).coeff w ≠ 0 := by
  classical
  have hex : ∃ w, ∃ j, ((transformed a l h u v φ).coeff j).coeff w ≠ 0 := by
    by_contra! bad
    exact hne (by ext j w; rw [coeff_zero,coeff_zero,bad w j])
  obtain ⟨j,hj⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,fun i => X_pow_dvd_iff.mpr (fun w hw => ?_),q.no_cancel hφ hj⟩
  exact Classical.byContradiction fun h => hw.not_ge (Nat.find_min' hex ⟨i,h⟩)

theorem Pair.inject (q : Pair a m s l h u v) (φ : R →ₐ[ℚ] R[X])
    (hφ : ∀ i, Pure i ((φ (p i)).coeff 1) ∧ φ (p i) = C ((φ (p i)).coeff 1) * X)
    (hne : transformed a l h u v φ ≠ 0) :
    ∃ w : ℕ, (∀ j, X^w ∣ (transformed a l h u v φ).coeff j) ∧
      ((transformed a l h u v φ).eval (-1)).coeff w ≠ 0 := by
  refine q.inject_graded ?_ hne
  intro i j
  by_cases hj : j = 1
  · subst j;exact (hφ i).1
  have e : (φ (p i)).coeff j = 0 := by
    conv_lhs => rw [(hφ i).2,← pow_one (X:R[X]),coeff_C_mul_X_pow,ite_eq_right hj]
  simp [e,Pure]

end StanleyM3.M3
