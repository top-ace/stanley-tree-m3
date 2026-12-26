module
public import StanleyM3.Disjoint.HighPair

/-! Two nested filtrations. A fixed first cost is projected again by
the number of selected increments. The original weight interval still
separates all root-variable powers after this second projection. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open HighCol (factors scaled)
open scoped Classical
variable {a m n s c k w : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {D : R[X][X]} {φ : R →ₐ[ℚ] R[X]} {d : ℕ → ℕ} {b F : R}

def stage (D : R[X][X]) (w : ℕ) : R[X] := (Bivariate.swap D).coeff w

theorem stage_coeff (D : R[X][X]) (w i : ℕ) :
    (stage D w).coeff i = (D.coeff i).coeff w := switched_coeff ..

theorem stage_eval (D : R[X][X]) (w : ℕ) (b : R) :
    (stage D w).eval b = (D.eval (C b)).coeff w := switched_eval ..

theorem stage_eval_at (D : R[X][X]) (w : ℕ) (A : R[X])
    (hD : ∀ i, X^w ∣ D.coeff i) :
    (stage D w).eval (A.coeff 0) = (D.eval A).coeff w := by
  rw [stage_eval]
  obtain ⟨G,hG⟩ := (C_dvd_iff_dvd_coeff ..).mpr hD
  rw [hG,eval_mul,eval_mul,eval_C,eval_C,coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_left le_rfl,ite_eq_left le_rfl,Nat.sub_self]
  exact HighCol.eval_same_zero _ coeff_C_zero

def Compatible (a : ℕ) (l h u v : Multiset RTree) (D : R[X][X]) : Prop :=
  ∀ i j w, layer (col a l h u v i) j = 0 → layer ((D.coeff i).coeff w) j = 0

theorem nested_compatible (a : ℕ) (l h u v : Multiset RTree) (w : ℕ) (hφ : Graded φ)
    (d : ℕ → ℕ) : Compatible a l h u v
      ((stage (transformed a l h u v φ) w).map (cost d).toRingHom) := by
  intro i j v' he
  rw [coeff_map,stage_coeff,transformed_coeff]
  change layer ((cost d ((φ (col a l h u v i)).coeff w)).coeff v') j = 0
  rw [(cost_graded d).comm,hφ.comm,he,map_zero,coeff_zero,map_zero,coeff_zero]

theorem compatible_eval (p : Pair a m s l h u v) (hc : Compatible a l h u v D)
    {A : R[X]} (ha : layer (A.coeff 0) 0 ≠ 0) (hv : X^n ∣ D.eval A) :
    ∀ i, X^n ∣ D.coeff i := by
  intro i
  refine X_pow_dvd_iff.mpr fun w hw => ?_
  induction w using Nat.strong_induction_on generalizing i with
  | ind w ih =>
    by_contra he
    have hex : ∃ j k, layer ((D.coeff k).coeff w) j ≠ 0 := ⟨_,i,(starts he).2⟩
    let j := Nat.find hex
    obtain ⟨k,hk⟩ := Nat.find_spec hex
    have hzero (k' d) (hd : d < j) : layer ((D.coeff k').coeff w) d = 0 :=
      by_contra fun hh => hd.not_ge (Nat.find_min' hex ⟨k',hh⟩)
    have hn : k < D.natDegree+1 := by
      by_contra! hh
      rw [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < k),coeff_zero] at hk
      exact hk (by simp [layer])
    have eq := initial_eval D A w j (fun i d hd => ih d hd i (by omega)) hzero
    rw [X_pow_dvd_iff.mp hv _ hw,sum_eq_single_of_mem k (mem_range.mpr hn)] at eq
    · exact mul_ne_zero hk (pow_ne_zero k ha) (eq.symm.trans (by simp [layer]))
    intro b _ hne
    apply mul_eq_zero_of_left
    by_contra hb
    exact hne (p.unique_column (mt (hc b j w) hb) (mt (hc k j w) hk))

def High (d : ℕ → ℕ) (n : ℕ) (F : R) := X^n ∣ cost d F

theorem high_columns (p : Pair a m s l h u v) (hφ : Graded φ)
    (hb : layer b 0 = -1)
    (he : High d n ((stage (transformed a l h u v φ) w).eval b)) :
    ∀ j, High d n ((φ (col a l h u v j)).coeff w) := by
  have hh : layer ((cost d b).coeff 0) 0 ≠ 0 := by
    rw [(cost_graded d).comm]
    rw [hb,map_neg,map_one,coeff_neg,coeff_one,ite_eq_left rfl,neg_ne_zero]
    exact one_ne_zero
  have ht : X^n ∣ (((stage (transformed a l h u v φ) w).map (cost d).toRingHom).eval
      ((cost d).toRingHom b)) := by
    rw [eval_map_apply]
    exact he
  intro j
  have hz := compatible_eval p (nested_compatible _ _ _ _ _ w hφ d) hh ht j
  rw [coeff_map,stage_coeff,transformed_coeff] at hz
  exact hz


def Thin (d : ℕ → ℕ) (n : ℕ) (F : R) := (cost d F).natDegree ≤ n

theorem Thin.sub {F G : R} (hF : Thin d n F) (hG : Thin d n G) : Thin d n (F-G) := by
  rw [Thin,map_sub]
  exact (natDegree_sub_le ..).trans (max_le hF hG)

theorem Thin.add {F G : R} (hF : Thin d n F) (hG : Thin d n G) : Thin d n (F+G) := by
  rw [Thin,map_add]
  exact natDegree_add_le_of_degree_le hF hG

theorem Thin.mul {F G : R} (hF : Thin d n F) (hG : Thin d m G) : Thin d (n+m) (F*G) := by
  rw [Thin,map_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add hF hG)

theorem Thin.zero (hF : Thin d n F) (hG : High d m F) (hm : n < m) : F = 0 := by
  by_contra hn
  have he := natDegree_le_of_dvd hG (nonzero_cost d hn)
  rw [natDegree_X_pow] at he
  exact hm.not_ge (he.trans hF)

theorem graded_unit (hφ : Graded φ) (d : ℕ → ℕ) (u : Multiset RTree) :
    (cost d ((φ (forest u)).coeff 0)).coeff 0 ≠ 0 := by
  have he : layer ((φ (forest u)).coeff 0) 0 = 1 := by
    rw [hφ.comm,(forest_bound _).2,map_one,coeff_one,ite_eq_left rfl]
  intro hz
  have ht := cost_constant d he
  rw [hz] at ht
  simp [layer] at ht

theorem remove_minor_at (p : Pair a m s l h u v) (hφ : Graded φ)
    (hd : ∀ i, X^w ∣ (transformed a l h u v φ).coeff i)
    (hm : (φ (forest u-forest v)).coeff w = 0) (i : ℕ) :
    (φ (col a l h u v i)).coeff w =
      ((factors (scaled φ) l - factors (scaled φ) h).coeff i).coeff w * (φ (forest u)).coeff 0 := by
  have hs := hd m
  rw [transformed_coeff,p.col_top] at hs
  have hc := remove_minor p hφ hd i
  have he : (transformed a l h u v φ).coeff i =
      (factors (scaled φ) l - factors (scaled φ) h).coeff i * φ (forest u) +
        (factors (scaled φ) h).coeff i * φ (forest u-forest v) := by
    rw [HighCol.transformed_difference p,HighCol.difference,coeff_sub,coeff_mul_C,coeff_mul_C,
      coeff_sub,map_sub]
    ring
  rw [← transformed_coeff,he,coeff_add,edge _ _ hc,left_edge _ _ hs,hm,mul_zero,add_zero]

theorem high_core (p : Pair a m s l h u v) (hφ : Graded φ)
    (hd : ∀ i, X^w ∣ (transformed a l h u v φ).coeff i)
    (hb : layer b 0 = -1)
    (he : High d m ((stage (transformed a l h u v φ) w).eval b))
    (hs : Thin d 1 ((φ (forest u-forest v)).coeff w)) :
    (φ (forest u-forest v)).coeff w = 0 ∧ ∀ i,
      High d m (((factors (scaled φ) l - factors (scaled φ) h).coeff i).coeff w) := by
  have hh := high_columns p hφ hb he
  have hm := hh m
  rw [p.col_top] at hm
  have hz := hs.zero hm (by have := p.three; omega)
  refine ⟨hz,fun i => ?_⟩
  have hi := hh i
  rw [remove_minor_at p hφ hd hz i,High,map_mul] at hi
  exact cancel_cost (graded_unit hφ _ _) hi


end StanleyM3.Disjoint
