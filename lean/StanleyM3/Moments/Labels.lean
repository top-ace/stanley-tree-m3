module
public import StanleyM3.Moments.Nodal

/-! Interpolation at the distinct labels of §2. The degree bound is
proved by extracting the leading coefficient, with no dimension count. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Finset Polynomial Lagrange
open scoped Classical
variable {K : Type*} [Field K] {m d : ℕ} {b : Fin m → K} {P : K[X]}

/-- Barycentric weights, the reciprocals of the derivatives of the node polynomial. -/
def alpha (b : Fin m → K) (i : Fin m) : K := nodalWeight univ b i

theorem alpha_derivative (b : Fin m → K) (i : Fin m) :
    alpha b i = ((derivative (rootsPoly b)).eval (b i))⁻¹ :=
  nodalWeight_eq_eval_derivative_nodal (mem_univ i)

theorem alpha_prod (b : Fin m → K) (i : Fin m) :
    alpha b i = (∏ j ∈ univ.erase i, (b i - b j))⁻¹ := by
  rw [alpha,nodalWeight,prod_inv_distrib]

theorem alpha_ne (hb : Function.Injective b) (i : Fin m) : alpha b i ≠ 0 :=
  nodalWeight_ne_zero hb.injOn (mem_univ i)

theorem alpha_cancel (hb : Function.Injective b) (i : Fin m) :
    alpha b i * (∏ j ∈ univ.erase i, (b i - b j)) = 1 := by
  rw [alpha_prod,inv_mul_cancel₀]
  exact prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hb.ne (mem_erase.mp hj).1.symm)

theorem alpha_map {F : Type*} [Field F] (φ : K →+* F) (b : Fin m → K) (i : Fin m) :
    φ (alpha b i) = alpha (φ ∘ b) i := by
  simp only [alpha_prod,map_inv₀,map_prod,map_sub,Function.comp_apply]

theorem weighted_coeff (hb : Function.Injective b) (hP : P.natDegree < m) :
    ∑ i, alpha b i * P.eval (b i) = P.coeff (m-1) := by
  have hd : P.degree < ↑(univ : Finset (Fin m)).card := by
    rw [card_univ,Fintype.card_fin]
    exact P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hP)
  have he := Lagrange.coeff_eq_sum hb.injOn hd
  rw [card_univ,Fintype.card_fin] at he
  rw [he]
  exact sum_congr rfl fun i _ => by rw [alpha_prod,mul_comm,div_eq_mul_inv]

theorem weighted_low (hb : Function.Injective b) (hP : P.natDegree + 1 < m) :
    ∑ i, alpha b i * P.eval (b i) = 0 := by
  rw [weighted_coeff hb (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem weighted_power (hb : Function.Injective b) {n : ℕ} (hn : n < m) :
    ∑ i, alpha b i * b i ^ n = if m-1 = n then 1 else 0 := by
  have he := weighted_coeff hb (P := X^n) (by rw [natDegree_X_pow]; exact hn)
  simpa only [eval_pow,eval_X,coeff_X_pow] using he

theorem poly_of_low_moments (hb : Function.Injective b) {v : Fin m → K}
    (h : ∀ n, n+d+1 < m → ∑ i, alpha b i * v i * b i ^ n = 0) :
    ∃ P : K[X], P.natDegree ≤ d ∧ ∀ i, P.eval (b i) = v i := by
  let P := interpolate univ b v
  have he (i : Fin m) : P.eval (b i) = v i :=
    eval_interpolate_at_node v hb.injOn (mem_univ i)
  refine ⟨P,?_,he⟩
  by_contra! hh
  have hp : P ≠ 0 := ne_zero_of_natDegree_gt (Nat.zero_le _ |>.trans_lt hh)
  have hd : P.natDegree < m := by
    rw [natDegree_lt_iff_degree_lt hp]
    simpa only [P,card_univ,Fintype.card_fin] using degree_interpolate_lt (s := univ) v hb.injOn
  let n := m-1-P.natDegree
  have hn : P.natDegree + n = m-1 := by unfold n; omega
  have hz : ∑ i, alpha b i * (P * X^n).eval (b i) = 0 := by
    simpa only [eval_mul,eval_pow,eval_X,he,← mul_assoc] using h n (by omega)
  rw [weighted_coeff hb (by rw [natDegree_mul_X_pow n hp,hn]; omega),← hn,coeff_mul_X_pow] at hz
  exact leadingCoeff_ne_zero.mpr hp hz

theorem low_moments_iff (hb : Function.Injective b) (u : Fin m → K) :
    (∀ n, n+d+1 < m → ∑ i, u i * b i ^ n = 0) ↔
      ∃ P : K[X], P.natDegree ≤ d ∧ ∀ i, u i = alpha b i * P.eval (b i) := by
  constructor
  · intro h
    have he (i : Fin m) : alpha b i * (u i / alpha b i) = u i :=
      mul_div_cancel₀ _ (alpha_ne hb i)
    obtain ⟨P,hP,hv⟩ := poly_of_low_moments hb (v := fun i => u i / alpha b i) (d := d)
      (fun n hn => by simp only [he]; exact h n hn)
    exact ⟨P,hP,fun i => by rw [hv,he]⟩
  rintro ⟨P,hP,hv⟩ n hn
  have he := weighted_low hb (P := P*X^n) (by
    have hp := @natDegree_mul_le K _ P (X^n)
    rw [natDegree_X_pow] at hp
    omega)
  simpa only [hv,eval_mul,eval_pow,eval_X,← mul_assoc] using he

end StanleyM3.Moments
