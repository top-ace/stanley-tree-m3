module
public import StanleyM3.Moments.Labels
public import Mathlib.Tactic.Ring

/-! Divided differences are adjoint to differentiation of interpolants
for the weighted pairing. Both linear assertions in Lemma ratios follow. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Finset Polynomial Lagrange
open scoped Classical
variable {K : Type*} [Field K] {m : ℕ} {b v d : Fin m → K}

/-- The diagonal term is zero. -/
def divided (b v : Fin m → K) (i : Fin m) : K :=
  ∑ j, (v i - v j) / (b i - b j)

/-- The operator adjoint to divided differences. -/
def paired (b d : Fin m → K) (i : Fin m) : K :=
  ∑ j, (d i + d j) / (b i - b j)

theorem divided_erase (b v : Fin m → K) (i : Fin m) :
    divided b v i = ∑ j ∈ univ.erase i, (v j - v i) / (b j - b i) := by
  rw [divided,Finset.sum_erase _ (by simp)]
  exact sum_congr rfl fun j _ => by rw [← neg_sub (v j),← neg_sub (b j),neg_div_neg_eq]

theorem paired_erase (b d : Fin m → K) (i : Fin m) :
    paired b d i = ∑ j ∈ univ.erase i, (d i + d j) / (b i - b j) := by
  rw [paired,Finset.sum_erase _ (by simp)]

theorem divided_paired (b v d : Fin m → K) :
    ∑ i, d i * divided b v i = ∑ i, v i * paired b d i := by
  let a := fun i j => v i * d j / (b i - b j)
  let c := fun i j => v i * d i / (b i - b j)
  have he (i j) : d i * ((v i - v j) / (b i - b j)) = c i j + a j i := by
    unfold c a
    rw [← neg_sub (b i) (b j),div_neg]
    simp only [div_eq_mul_inv]
    ring
  have he' (i j) : v i * ((d i + d j) / (b i - b j)) = c i j + a i j := by
    unfold c a
    rw [← mul_div_assoc,mul_add,add_div]
  simp only [divided,paired,mul_sum,he,he',sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => a j i)]

theorem interpolation_formula (hb : Function.Injective b)
    {P : K[X]} (hP : P.degree < m) (hd : ∀ i, d i = alpha b i * P.eval (b i)) :
    P = ∑ j, C (d j) * nodal (univ.erase j) b := by
  have hp : P.degree < ↑(univ : Finset (Fin m)).card := by simpa using hP
  rw [eq_interpolate hb.injOn hp,interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
  refine sum_congr rfl fun j _ => ?_
  rw [hd j,alpha,map_mul,← nodal_erase_eq_nodal_div (mem_univ j),mul_right_comm]

theorem paired_derivative (hb : Function.Injective b) {P : K[X]}
    (hP : P.degree < m) (hd : ∀ i, d i = alpha b i * P.eval (b i)) (i : Fin m) :
    paired b d i = alpha b i * (derivative P).eval (b i) := by
  rw [interpolation_formula hb hP hd,map_sum,eval_finsetSum]
  simp only [derivative_C_mul,eval_mul,eval_C]
  rw [← add_sum_erase _ _ (mem_univ i),derivative_nodal,eval_finsetSum,
    mul_sum,← sum_add_distrib,mul_sum,paired_erase]
  refine sum_congr rfl fun j hj => ?_
  have hji := (mem_erase.mp hj).1
  rw [eval_nodal_derivative_eval_node_eq (mem_erase.mpr ⟨hji.symm,mem_univ i⟩),
    show (univ.erase j).erase i = (univ.erase i).erase j from Finset.erase_right_comm]
  have he : alpha b i * (nodal ((univ.erase i).erase j) b).eval (b i) = (b i - b j)⁻¹ := by
    have hn := sub_ne_zero.mpr (hb.ne hji.symm)
    rw [eval_nodal,← one_div,eq_div_iff hn,mul_assoc,
      Finset.prod_erase_mul _ _ hj,alpha_cancel hb]
  rw [div_eq_mul_inv,← he]
  ring

variable [CharZero K]

theorem paired_kernel (hb : Function.Injective b) (hd : ∀ i, paired b d i = 0) :
    ∃ γ : K, ∀ i, d i = γ * alpha b i := by
  let P := interpolate univ b (fun i => d i / alpha b i)
  have hP : P.degree < m := by
    simpa only [P,card_univ,Fintype.card_fin] using
      degree_interpolate_lt (s := univ) (fun i => d i / alpha b i) hb.injOn
  have he (i : Fin m) : d i = alpha b i * P.eval (b i) := by
    rw [show P = _ from rfl,eval_interpolate_at_node _ hb.injOn (mem_univ i),
      mul_div_cancel₀ _ (alpha_ne hb i)]
  have hz : derivative P = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero univ hb.injOn
    · rw [card_univ,Fintype.card_fin]
      exact degree_derivative_le.trans_lt hP
    intro i _
    exact (mul_eq_zero.mp ((paired_derivative hb hP he i).symm.trans (hd i))).resolve_left
      (alpha_ne hb i)
  refine ⟨P.coeff 0,fun i => ?_⟩
  rw [he i,eq_C_of_derivative_eq_zero hz,eval_C,coeff_C_zero,mul_comm]

theorem divided_moment (hb : Function.Injective b) {c : K}
    (hv : ∀ i, divided b v i = c) {n : ℕ} (hn : n+2 < m) :
    ∑ i, alpha b i * v i * b i ^ n = 0 := by
  let d i := alpha b i * b i ^ (n+1)
  have hd : ∑ i, d i = 0 := by
    rw [show (∑ i, d i) = _ from weighted_power hb (show n+1 < m by omega),
      ite_eq_right (by omega)]
  have he := divided_paired b v d
  simp_rw [hv,← sum_mul,hd,zero_mul] at he
  have hP : (X^(n+1) : K[X]).degree < m := by
    rw [degree_X_pow]
    exact_mod_cast (show n+1 < m by omega)
  have hp (i : Fin m) : v i * paired b d i =
      ((n+1 : ℕ) : K) * (alpha b i * v i * b i ^ n) := by
    rw [paired_derivative hb hP (fun i => by rw [eval_pow,eval_X]),
      derivative_X_pow,Nat.add_sub_cancel,eval_mul,eval_pow,eval_X,eval_C]
    ring
  simp_rw [hp,← mul_sum] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

/-- First assertion of the divided-differences lemma, in characteristic zero. -/
theorem divided_affine (hb : Function.Injective b) {c : K} (hv : ∀ i, divided b v i = c) :
    ∃ A β : K, ∀ i, v i = A + β * b i := by
  obtain ⟨P,hP,he⟩ := poly_of_low_moments hb (v := v) (d := 1)
    (fun n hn => divided_moment hb hv hn)
  refine ⟨P.coeff 0,P.coeff 1,fun i => ?_⟩
  rw [← he i,eval_eq_sum_range' (n := 2) (by omega)]
  simp [Finset.sum_range_succ]

end StanleyM3.Moments
