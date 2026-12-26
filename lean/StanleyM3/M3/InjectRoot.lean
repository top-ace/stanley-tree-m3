module
public import StanleyM3.M3.Inject
public import StanleyM3.M3.Recurrence

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {φ : R →ₐ[ℚ] R[X]} {D : R[X][X]} {z : R[X]}

theorem poly_edge {f g : R[X]} (hf : ∀ j < i, f.coeff j = 0) :
    (f*g).coeff i = f.coeff i * g.coeff 0 := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (i,0) (by simp)]
  rintro ⟨b,c⟩ hb he
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hb he
  rw [hf b (by omega),zero_mul]

theorem layer_power_zero (F : R) (k : ℕ) : layer (F^k) 0 = (layer F 0)^k := by
  induction k with
  | zero => simp [layer]
  | succ k ih =>
    rw [pow_succ,product_at _ (fun _ h => (Nat.not_lt_zero _ h).elim),ih,pow_succ]

theorem coeff_power_zero (z : R[X]) (k : ℕ) : (z^k).coeff 0 = z.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,poly_edge (fun _ h => (Nat.not_lt_zero _ h).elim),ih,pow_succ]

theorem initial_eval (D : R[X][X]) (z : R[X]) (i j : ℕ)
    (hc : ∀ k w, w < i → (D.coeff k).coeff w = 0)
    (hl : ∀ k w, w < j → layer ((D.coeff k).coeff i) w = 0) :
    layer ((D.eval z).coeff i) j =
      ∑ k ∈ Finset.range (D.natDegree+1),
        layer ((D.coeff k).coeff i) j * (layer (z.coeff 0) 0)^k := by
  rw [eval_eq_sum_range,finsetSum_coeff]
  have sl {ι : Type} (s : Finset ι) (f : ι → R) :
      layer (∑ t ∈ s, f t) j = ∑ t ∈ s, layer (f t) j := by
    simp only [layer,map_sum,finsetSum_coeff]
  rw [sl]
  apply Finset.sum_congr rfl
  intro k _
  rw [poly_edge (hc k),coeff_power_zero,mul_comm,product_at _ (agree_zero.mpr (hl k)),
    layer_power_zero,mul_comm]

theorem Pair.eval_nonzero (q : Pair a m s l h u v) (hφ : Graded φ)
    (hz : layer (z.coeff 0) 0 ≠ 0)
    (hc : ∀ k w, w < i → ((transformed a l h u v φ).coeff k).coeff w = 0)
    (he : ∃ k, ((transformed a l h u v φ).coeff k).coeff i ≠ 0) :
    ((transformed a l h u v φ).eval z).coeff i ≠ 0 := by
  classical
  let D := transformed a l h u v φ
  have ex : ∃ j k, layer ((D.coeff k).coeff i) j ≠ 0 := by
    obtain ⟨k,hk⟩ := he
    exact ⟨_,k,(starts hk).2⟩
  let j := Nat.find ex
  obtain ⟨k,hk⟩ := Nat.find_spec ex
  have low (k' w) (hw : w < j) : layer ((D.coeff k').coeff i) w = 0 :=
    Classical.byContradiction fun h => hw.not_ge (Nat.find_min' ex ⟨k',h⟩)
  have back (b : ℕ) (hb : layer ((D.coeff b).coeff i) j ≠ 0) :
      layer (col a l h u v b) j ≠ 0 := by
    intro e
    apply hb
    rw [show D.coeff b = _ from transformed_coeff ..,hφ.comm,e,map_zero,coeff_zero]
  have hn : k < D.natDegree+1 := by
    by_contra! h
    apply hk
    rw [coeff_eq_zero_of_natDegree_lt (show D.natDegree < k by omega),coeff_zero]
    simp [layer]
  intro bad
  have e := initial_eval D z i j hc low
  rw [show (D.eval z).coeff i = 0 from bad,Finset.sum_eq_single_of_mem k
    (Finset.mem_range.mpr hn)] at e
  · exact mul_ne_zero hk (pow_ne_zero k hz) (e.symm.trans (by simp [layer]))
  intro b _ hb
  exact mul_eq_zero_of_left (Classical.byContradiction fun h => hb (q.unique_column
    (back b h) (back k hk))) _

theorem Pair.eval_dvd (q : Pair a m s l h u v) (hφ : Graded φ)
    (hz : layer (z.coeff 0) 0 ≠ 0) (hv : X^n ∣ (transformed a l h u v φ).eval z) :
    ∀ i, X^n ∣ (transformed a l h u v φ).coeff i := by
  intro i
  apply X_pow_dvd_iff.mpr
  intro j
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    intro hj
    by_contra he
    exact q.eval_nonzero hφ hz (fun k w hw => ih w hw k (by omega)) ⟨i,he⟩
      (X_pow_dvd_iff.mp hv j hj)

end StanleyM3.M3
