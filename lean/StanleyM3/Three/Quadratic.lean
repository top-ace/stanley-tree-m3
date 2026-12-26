module
public import StanleyM3.Three.EdgeMix

/-! Divisibility of the free expansion through degree two. An
increment absent from the leading face can be removed by congruence. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
open MvPolynomial (pderiv)

variable {T : R →ₐ[ℚ] R[X]} {D : ℕ → R[X]}

theorem ray_affine (hD : ∀ i ∉ S, D i = 0)
    (hh : ∀ i ∈ S, ∀ j ∈ S, pderiv j (pderiv i F) = 0) :
    ray T D F = C (T F) + X*C (∑ i ∈ S, D i*T (pderiv i F)) := by
  let b := ∑ i ∈ S, D i*T (pderiv i F)
  have hz : derivative (ray T D F-X*C b) = 0 := by
    rw [derivative_sub,ray_derivative T hD,derivative_mul,derivative_X,derivative_C,mul_zero,
      one_mul,add_zero,sub_eq_zero]
    unfold b
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    rw [ray_const hD (fun j hj => by rw [hh i hi j hj,map_zero]),map_mul]
  have he := eq_C_of_derivative_eq_zero hz
  rw [coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_X,zero_mul,sub_zero,ray_zero] at he
  exact sub_eq_iff_eq_add.mp he

theorem moved_double (hD : ∀ i ∉ S, D i = 0)
    (hh : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, pderiv k (pderiv j (pderiv i F)) = 0) :
    2 * moved T D F = 2 * (T F + ∑ i ∈ S, D i*T (pderiv i F)) +
      ∑ i ∈ S, D i * ∑ j ∈ S, D j*T (pderiv j (pderiv i F)) := by
  rw [← ray_one,← ray_zero T D F]
  apply affine_eval
  rw [ray_derivative T hD,map_sum,map_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [ray_affine hD (hh i hi),map_mul,map_mul]
  ring

theorem free_order (h₀ : X^n ∣ geom F) (h₁ : ∀ i ∈ S, X^n ∣ geom (pderiv i F))
    (h₂ : ∀ i ∈ S, ∀ j ∈ S, X^n ∣ geom (pderiv j (pderiv i F)))
    (h₃ : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, pderiv k (pderiv j (pderiv i F)) = 0) :
    X^n ∣ free S F := by
  have he : X^n ∣ 2 * free S F := by
    rw [free,moved_double (pay_zero S _ _) h₃]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_add (encode_order h₀)
      (dvd_sum fun i hi => dvd_mul_of_dvd_right (encode_order (h₁ _ hi)) _)) _)
      (dvd_sum fun i hi => dvd_mul_of_dvd_right
        (dvd_sum fun j hj => dvd_mul_of_dvd_right (encode_order (h₂ _ hi _ hj)) _) _)
  have ht := dvd_mul_of_dvd_right he (C Disjoint.half)
  rwa [← mul_assoc,← map_ofNat C 2,← map_mul,half_mul,map_one,one_mul] at ht

theorem erase_free (r : ℕ) (S : Finset ℕ) (F : R) :
    C (p r) ∣ free S F - free (S.erase r) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [free,moved]
  | add F G hF hG =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hF hG
  | mul_X F j hF =>
    have hm : C (p r) ∣ free S (p j)-free (S.erase r) (p j) := by
      rw [free_p,free_p,add_sub_add_left_eq_sub]
      by_cases he : j=r
      · subst j; simp; split <;> simp
      simp [he]
    rw [map_mul,map_mul,← sub_add_sub_cancel _ (free (S.erase r) F * free S (p j)),
      ← sub_mul,← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_left hF _) (dvd_mul_of_dvd_right hm _)

theorem factor_at (r : ℕ) (h : X^(n+1) ∣ free (S.erase r) F) :
    p r ∣ (free S F).coeff n := by
  obtain ⟨G,hG⟩ := erase_free r S F
  have he := congrArg (fun Q : R[X] => Q.coeff n) hG
  rw [coeff_sub,X_pow_dvd_iff.mp h _ (by omega),sub_zero,coeff_C_mul] at he
  exact ⟨_,he⟩

end StanleyM3.Three

