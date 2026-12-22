module
public import StanleyM3.HFT.ReverseMonic
public import Mathlib.Algebra.Polynomial.Bivariate
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}

open Polynomial.Bivariate WeightFace
variable {F G : K[X][X]} {P : E[X]} {k : ℕ}

theorem swap_coeff (F : K[X][X]) (i b : ℕ) :
    ((swap F).coeff i).coeff b = (F.coeff b).coeff i := by
  induction F using Polynomial.induction_on' with
  | add F G h h' => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,h,h']
  | monomial n f =>
    rw [swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,← C_mul_X_pow_eq_monomial,
      coeff_C_mul_X_pow]
    split <;> simp

theorem swap_degree (h : ∀ b, (F.coeff b).natDegree ≤ k) : (swap F).natDegree ≤ k := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  ext b
  rw [swap_coeff,coeff_eq_zero_of_natDegree_lt ((h b).trans_lt hi),coeff_zero]

theorem swap_eval (u t : E) (F : K[X][X]) :
    ((swap F).map (along K t)).eval u = (F.map (along K u)).eval t := by
  induction F using Polynomial.induction_on' with
  | add F G h h' => rw [map_add,Polynomial.map_add,Polynomial.map_add,eval_add,eval_add,h,h']
  | monomial n f =>
    have he : (along K t).comp C = algebraMap K E := RingHom.ext fun a => aeval_C t a
    rw [swap_monomial,Polynomial.map_mul,Polynomial.map_map,he,Polynomial.map_C,
      eval_mul,eval_C,eval_map_algebraMap,← C_mul_X_pow_eq_monomial,
      Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      eval_mul,eval_C,eval_pow,eval_X]
    change _ * (aeval t (X^n : K[X])) = _
    rw [map_pow,aeval_X]; rfl

theorem width_lift (h : Width K u k P) :
    ∃ F : K[X][X], F.map (along K u) = P ∧ (swap F).natDegree ≤ k := by
  classical
  choose f hd he using h
  let F := ∑ i ∈ Finset.range (P.natDegree+1), C (f i) * X^i
  refine ⟨F,?_,swap_degree ?_⟩
  · unfold F
    rw [Polynomial.map_sum]
    conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
    change C (aeval u (f i)) * _ = _
    rw [he]
  intro b
  unfold F
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => by
    rw [coeff_C_mul_X_pow]
    split
    · exact hd i
    simp

theorem rev_dvd (ht : Transcendental K t) {R : K[X][X]}
    (hm : R.Monic) (hr : R.map (along K t) = revPoly K t u)
    (he : (F.map (along K t)).eval u = 0) : R ∣ F := by
  let H := K⟮t⟯
  let φ : K[X] →+* H := (along K t).codRestrict H (fun f => poly_mem f t)
  have hφ : (algebraMap H E).comp φ = along K t := rfl
  have hf : aeval u (F.map φ) = 0 := by
    rw [← eval_map_algebraMap,Polynomial.map_map,hφ,he]
  have hd := map_dvd (mapRingHom (algebraMap H E)) (minpoly.dvd H u hf)
  change revPoly K t u ∣ (F.map φ).map (algebraMap H E) at hd
  rw [Polynomial.map_map,hφ,← hr] at hd
  exact (Polynomial.map_dvd_map _ (show Function.Injective (along K t) from
    transcendental_iff_injective.mp ht) hm).mp hd

end StanleyM3.HFT.Low
