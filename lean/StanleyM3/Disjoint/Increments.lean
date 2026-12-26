module
public import StanleyM3.Disjoint.Taylor
public import StanleyM3.Obstruction.Jets

/-! Cost deformations of a weight-preserving baseline. Each marked
variable is independently incremented by its own label times a scalar.
This makes every coefficient pure of its original weight. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open MvPolynomial (pderiv)
open Obstruction (skipCost skipCost_coeff skipCost_restore)
variable {a m s c k i n : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {S : Finset ℕ} {d : ℕ → ℕ} {χ : R →ₐ[ℚ] R} {F G : R}

def base (χ : R →ₐ[ℚ] R) : R →ₐ[ℚ] R[X] :=
  MvPolynomial.aeval fun i => C (χ (p i))*X^i

theorem base_p (χ : R →ₐ[ℚ] R) (i : ℕ) : base χ (p i) = C (χ (p i))*X^i :=
  MvPolynomial.aeval_X ..

theorem base_eq (χ : R →ₐ[ℚ] R) (F : R) : base χ F = (wt F).map χ.toRingHom := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [base,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg => rw [map_add,hf,hg,map_add,Polynomial.map_add]
  | mul_X F i hf =>
    rw [map_mul,base_p,hf,map_mul,wt_p,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]; rfl

theorem base_coeff (χ : R →ₐ[ℚ] R) (F : R) (i : ℕ) :
    (base χ F).coeff i = χ (layer F i) := by rw [base_eq,coeff_map]; rfl

theorem base_agree (χ : R →ₐ[ℚ] R) (he : Agree i F G) :
    X^i ∣ base χ (F-G) := by
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [base_coeff,Path.layer_sub,he _ hj,sub_self,map_zero]

def pay (S : Finset ℕ) (e z : ℕ → ℕ) (i : ℕ) : R[X] :=
  if i ∈ S then C (z i:R) * C (p i) * X ^ e i else 0

theorem pay_zero (S : Finset ℕ) (e z : ℕ → ℕ) (i : ℕ) (hi : i ∉ S) :
    pay S e z i = 0 := ite_eq_right hi

theorem moved_graded (hc : ∀ i, Pure i (χ (p i))) (S : Finset ℕ) (e z : ℕ → ℕ) :
    Graded (moved (base χ) (pay S e z)) := by
  intro i j
  have hz : Pure i ((z i:R) * p i) := by
    rw [Pure,map_mul,map_natCast,wt_p,map_mul,map_natCast,mul_assoc]
  rw [moved_p,base_p,pay,coeff_add,coeff_C_mul_X_pow,← map_mul]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,coeff_C_mul_X_pow]
    unfold Pure at hz hc
    split_ifs <;> simp only [add_zero,zero_add,Pure,map_zero,map_add,add_mul,hc i,hz,zero_mul]
  rw [ite_eq_right hi,coeff_zero,add_zero]
  split
  · exact hc i
  simp [Pure]

/-- Assumptions for the normalized joint moments. They are imposed only
on differences, so all common quadratic terms may be translated away. -/
structure Marks (χ : R →ₐ[ℚ] R) (k : ℕ) (t : Multiset RTree)
    (S : Finset ℕ) (d : ℕ → ℕ) : Prop where
  pure : ∀ i, Pure i (χ (p i))
  bound : ∀ i ∈ S, d i ≤ k
  common : ∀ x ∈ t, ∀ y ∈ t, ∀ i ∈ S, X^(d i) ∣ base χ (pderiv i (x.Q-y.Q))
  quadratic : ∀ x ∈ t, ∀ y ∈ t, ∀ i ∈ S, ∀ j ∈ S,
    base χ (pderiv j (pderiv i (x.Q-y.Q))) = 0
  cubic : ∀ x ∈ t, ∀ y ∈ t, ∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ S,
    pderiv u (pderiv j (pderiv i (x.Q-y.Q))) = 0

theorem skip_sub {K : Type} [CommRing K] {F G : K[X]} (hd : X^n ∣ F-G) :
    F-G = X^n * (skipCost n F - skipCost n G) := by
  have he : skipCost n F - skipCost n G = skipCost n (F-G) := by
    ext i
    rw [coeff_sub,skipCost_coeff,skipCost_coeff,skipCost_coeff,coeff_sub]
  rw [he,skipCost_restore hd]

def bare (χ : R →ₐ[ℚ] R) (k : ℕ) (x : RTree) := skipCost k (base χ x.Q)

def slope (χ : R →ₐ[ℚ] R) (d : ℕ → ℕ) (i : ℕ) (x : RTree) :=
  skipCost (d i) (base χ (pderiv i x.Q))


variable {q : Alpha a m s c k l h u v} {t : Multiset RTree}

def price (k : ℕ) (d : ℕ → ℕ) (i : ℕ) := k-d i
def charge (χ : R →ₐ[ℚ] R) (k : ℕ) (S : Finset ℕ) (d z : ℕ → ℕ) :=
  moved (base χ) (pay S (price k d) z)

theorem Marks.difference (w : Marks χ k t S d) (z : ℕ → ℕ) (hx : x ∈ t) (hy : y ∈ t) :
    charge χ k S d z (x.Q-y.Q) =
      base χ (x.Q-y.Q) + X^k * ∑ i ∈ S, C (z i:R) * (C (p i) * (slope χ d i x-slope χ d i y)) := by
  rw [charge,moved_quadratic (pay_zero S _ z) (w.quadratic _ hx _ hy)
    (w.cubic _ hx _ hy),mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hd := w.common _ hx _ hy _ hi
  rw [map_sub,map_sub] at hd
  rw [pay,ite_eq_left hi,map_sub,map_sub,skip_sub hd,price,slope,slope]
  rw [← mul_assoc (C _ * C _ * _),mul_assoc (C _ * C _),← pow_add,Nat.sub_add_cancel (w.bound i hi)]
  ring

theorem Marks.normalized (q : Alpha a m s c k l h u v) (w : Marks χ k (l+h) S d)
    (z : ℕ → ℕ) : ∃ B, ∀ x ∈ l+h, charge χ k S d z (tailQ x) =
      B + X^k * pencil (bare χ k) S p (slope χ d) z x := by
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  refine ⟨charge χ k S d z (tailQ y) - X^k*pencil (bare χ k) S p (slope χ d) z y,?_⟩
  intro x hx
  have hh := base_agree χ (q.failure.prefix.qagree q.toPair (by have := q.half; omega) hx hy')
  rw [map_sub] at hh
  have he : charge χ k S d z (tailQ x) - charge χ k S d z (tailQ y) =
      charge χ k S d z (x.Q-y.Q) := by
    rw [← map_sub,tailQ,tailQ,q.maximal _ hx,q.maximal _ hy',sub_sub_sub_cancel_right]
  rw [w.difference z hx hy',map_sub (base χ),skip_sub hh] at he
  simp only [mul_sub,sum_sub_distrib] at he
  unfold pencil bare
  linear_combination he

/-- All joint moments of the normalized columns through degree m−1
agree modulo tᵏ, including the case of unequal smaller forests. -/
theorem alphamom (q : Alpha a m s c k l h u v) (w : Marks χ k (l+h) S d) :
    Joint l h k m (bare χ k) S (slope χ d) := by
  apply polarize (b := p) (fun i _ => MvPolynomial.X_ne_zero i)
  intro z j hj
  obtain ⟨B,he⟩ := w.normalized q z
  exact normalized_power q.toPair (moved_graded w.pure S _ z) he hj


end StanleyM3.Disjoint
