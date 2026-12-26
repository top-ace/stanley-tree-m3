module
public import StanleyM3.Pairing.Pencil

/-! Extract weight coefficientwise in a marking parameter. Rational
values suffice to identify the resulting polynomial. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {P Q : R[X]}

abbrev scalar (z : ℚ) : R := MvPolynomial.C z

theorem pure_scalar (z : ℚ) : Pure 0 (scalar z) := by
  simp [Pure,scalar,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]

theorem pure_mul {A B : R} (ha : Pure i A) (hb : Pure j B) : Pure (i+j) (A*B) := by
  rw [Pure,map_mul,ha,hb,map_mul,pow_add,mul_mul_mul_comm]

theorem pure_pow {A : R} (ha : Pure i A) (n : ℕ) : Pure (i*n) (A^n) := by
  rw [Pure,map_pow,ha,mul_pow,map_pow,pow_mul]

theorem layer_zero_mul (ha : Pure 0 A) (F : R) (i : ℕ) :
    layer (A*F) i = A * layer F i := by
  rw [layer,map_mul,ha,pow_zero,mul_one,coeff_C_mul]; rfl

theorem layer_mul_zero (ha : Pure 0 A) (F : R) (i : ℕ) :
    layer (F*A) i = layer F i * A := by
  rw [mul_comm,layer_zero_mul ha,mul_comm]

theorem layer_sum {ι : Type} (s : Finset ι) (f : ι → R) (i : ℕ) :
    layer (∑ j ∈ s, f j) i = ∑ j ∈ s, layer (f j) i := by
  simp only [layer,map_sum,finsetSum_coeff]

theorem layer_pure_eq (h : Pure i F) : layer F i = F := by
  rw [layer,h,coeff_C_mul_X_pow,ite_eq_left rfl]

def focus (i : ℕ) (P : R[X]) : R[X] :=
  P.sum fun j c => monomial j (layer c i)

theorem focus_add (i : ℕ) (P Q : R[X]) : focus i (P+Q) = focus i P + focus i Q := by
  exact sum_add_index _ _ _ (by simp [layer]) (by simp [Connected.layer_add])

theorem focus_monomial (i j : ℕ) (c : R) :
    focus i (monomial j c) = monomial j (layer c i) := by
  rw [focus,sum_monomial_index _ _ (by simp [layer])]

theorem focus_coeff (P : R[X]) (i j : ℕ) : (focus i P).coeff j = layer (P.coeff j) i := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => rw [focus_add,coeff_add,coeff_add,Connected.layer_add,h,k]
  | monomial n a =>
    rw [focus_monomial,coeff_monomial_apply,coeff_monomial_apply]
    split <;> simp [layer]

theorem focus_eval (P : R[X]) (i : ℕ) (ha : Pure 0 A) :
    (focus i P).eval A = layer (P.eval A) i := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => rw [focus_add,eval_add,eval_add,Connected.layer_add,h,k]
  | monomial n a =>
    have ha' := pure_pow ha n
    rw [zero_mul] at ha'
    rw [focus_monomial,eval_monomial,eval_monomial,layer_mul_zero ha']

theorem scalar_ext (h : ∀ z : ℚ, P.eval (scalar z) = Q.eval (scalar z)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (show Function.Injective scalar from MvPolynomial.C_injective _ _))
  rintro _ ⟨z,rfl⟩
  exact h z

theorem agree_coeff (h : ∀ z : ℚ, Agree n (P.eval (scalar z)) (Q.eval (scalar z))) (j : ℕ) :
    Agree n (P.coeff j) (Q.coeff j) := by
  intro i hi
  have he : focus i P = focus i Q := scalar_ext (fun z => by
    rw [focus_eval P i (pure_scalar z),focus_eval Q i (pure_scalar z),h z i hi])
  rw [← focus_coeff,← focus_coeff,he]

theorem focus_eval_add (P Q : R[X]) (i : ℕ) (h : ∀ z : ℚ,
    layer (P.eval (scalar z)) i = Q.eval (scalar z)) : focus i P = Q := by
  apply scalar_ext
  intro z
  rw [focus_eval _ _ (pure_scalar z),h]

end StanleyM3.Pairing

