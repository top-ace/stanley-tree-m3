module
public import StanleyM3.Moments.PolygonPowers

/-! For a square root t of the leading coefficient, the off-diagonal
slopes s in any one row give all the nontrivial m-th roots of unity by
the map (s+t)/(s−t). -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Polynomial Finset
open scoped Classical
variable {K F : Type*} [Field K] [Field F] {m : ℕ}
variable {b : Fin m → K} {q : K[X]} {i j : Fin m} {t : K}

structure Quadratic (b : Fin m → K) (q : K[X]) : Prop where
  size : 3 ≤ m
  inj : Function.Injective b
  degree : q.natDegree ≤ 2
  values : ∀ i, q.eval (b i) = alpha b i ^ 2

theorem Quadratic.map (h : Quadratic b q) (φ : K →+* F) :
    Quadratic (φ ∘ b) (q.map φ) := by
  refine ⟨h.size,φ.injective.comp h.inj,natDegree_map_le.trans h.degree,fun i => ?_⟩
  rw [Function.comp_apply,eval_map,eval₂_at_apply,h.values,map_pow,alpha_map]

theorem Quadratic.eval_node (h : Quadratic b q) (i : Fin m) :
    alpha b i ^ 2 = q.coeff 0 + q.coeff 1 * b i + q.coeff 2 * b i ^ 2 := by
  rw [← h.values i,eval_eq_sum_range' (n := 3) (by have := h.degree; omega)]
  simp [Finset.sum_range_succ]

theorem slope_mul (hb : Function.Injective b) (hij : i ≠ j) :
    slope b i j * (b j - b i) = alpha b i + alpha b j :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr (hb.ne hij.symm))

theorem Quadratic.secant (h : Quadratic b q) (hij : i ≠ j) :
    slope b i j * (alpha b j - alpha b i) = q.coeff 2 * (b j + b i) + q.coeff 1 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr (h.inj.ne hij.symm))
  linear_combination (alpha b j - alpha b i) * (slope_mul h.inj hij) +
    (h.eval_node j) - (h.eval_node i)

def turn (b : Fin m → K) (t : K) (i j : Fin m) : K :=
  if i = j then 1 else (slope b i j + t) / (slope b i j - t)

variable [CharZero K]

theorem Quadratic.top_ne (h : Quadratic b q) : q.coeff 2 ≠ 0 :=
  quadratic_nonzero h.size h.inj h.degree h.values

theorem Quadratic.exact_degree (h : Quadratic b q) : q.natDegree = 2 :=
  le_antisymm h.degree (le_natDegree_of_ne_zero h.top_ne)

theorem Quadratic.root_ne (h : Quadratic b q) (ht : t^2 = q.coeff 2) : t ≠ 0 := by
  intro he
  apply h.top_ne
  rw [← ht,he,zero_pow (by decide)]

theorem Quadratic.slope_powers (h : Quadratic b q) (ht : t^2 = q.coeff 2) (hij : i ≠ j) :
    (slope b i j + t)^m = (slope b i j - t)^m := by
  rw [← sub_eq_zero,← mul_delta,ht,delta_slope h.inj h.degree h.values hij,mul_zero]

theorem Quadratic.slope_sq_ne (h : Quadratic b q) (hij : i ≠ j) :
    slope b i j ^ 2 ≠ q.coeff 2 := by
  intro hs
  have he := h.slope_powers hs hij
  have hn : slope b i j ≠ 0 := h.root_ne hs
  rw [sub_self,zero_pow (by have := h.size; omega),← two_mul] at he
  exact pow_ne_zero m (mul_ne_zero (by norm_num) hn) he

theorem Quadratic.den_ne (h : Quadratic b q) (ht : t^2 = q.coeff 2) (hij : i ≠ j) :
    slope b i j - t ≠ 0 := by
  intro he
  exact h.slope_sq_ne hij (by rw [sub_eq_zero.mp he,ht])

theorem Quadratic.slope_inj (h : Quadratic b q) (i : Fin m) :
    Set.InjOn (slope b i) {j | i ≠ j} := by
  intro j hj k hk he
  by_contra hne
  apply h.slope_sq_ne hj
  apply mul_right_cancel₀ (sub_ne_zero.mpr (h.inj.ne hne))
  have h₁ := slope_mul h.inj hj
  have h₂ := slope_mul h.inj hk
  have h₃ := h.secant hj
  have h₄ := h.secant hk
  rw [← he] at h₂ h₄
  linear_combination slope b i j * (h₁ - h₂) + h₃ - h₄

theorem Quadratic.turn_power (h : Quadratic b q) (ht : t^2 = q.coeff 2) (i j : Fin m) :
    turn b t i j ^ m = 1 := by
  by_cases hij : i = j
  · rw [turn,ite_eq_left hij,one_pow]
  rw [turn,ite_eq_right hij,div_pow,h.slope_powers ht hij,
    div_self (pow_ne_zero _ (h.den_ne ht hij))]

theorem Quadratic.turn_eq_one (h : Quadratic b q) (ht : t^2 = q.coeff 2) :
    turn b t i j = 1 ↔ i = j := by
  by_cases hij : i = j
  · simp [turn,hij]
  rw [turn,ite_eq_right hij,div_eq_one_iff_eq (h.den_ne ht hij)]
  refine iff_of_false (fun he => h.root_ne ht ?_) hij
  linear_combination he / 2

theorem Quadratic.turn_inj (h : Quadratic b q) (ht : t^2 = q.coeff 2) (i : Fin m) :
    Function.Injective (turn b t i) := by
  intro j k he
  by_cases hj : i = j
  · exact hj.symm.trans ((h.turn_eq_one ht).mp (he.symm.trans ((h.turn_eq_one ht).mpr hj)))
  by_cases hk : i = k
  · exact ((h.turn_eq_one ht).mp (he.trans ((h.turn_eq_one ht).mpr hk))).symm.trans hk
  rw [turn,turn,ite_eq_right hj,ite_eq_right hk,
    div_eq_div_iff (h.den_ne ht hj) (h.den_ne ht hk)] at he
  apply h.slope_inj i hj hk
  apply mul_left_cancel₀ (h.root_ne ht)
  linear_combination -he / 2

theorem Quadratic.turn_onto (h : Quadratic b q) (ht : t^2 = q.coeff 2) (i : Fin m)
    {ζ : K} (hζ : ζ^m = 1) : ∃ j, turn b t i j = ζ := by
  have hm : 0 < m := by have := h.size; omega
  have he : univ.image (turn b t i) = nthRootsFinset m 1 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact (mem_nthRootsFinset hm _).mpr (h.turn_power ht i j)
    rw [card_image_of_injective _ (h.turn_inj ht i),card_univ,Fintype.card_fin,nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have hmζ := (mem_nthRootsFinset hm _).mpr hζ
  rw [← he] at hmζ
  obtain ⟨j,_,h⟩ := mem_image.mp hmζ
  exact ⟨j,h⟩

end StanleyM3.Moments
