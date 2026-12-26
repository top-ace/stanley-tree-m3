module
public import StanleyM3.GeneralMarks.Increment
public import StanleyM3.Disjoint.GeoMoments

/-! Translation in the free variable and joint moments without any
upper bound on the mark degree. All comparisons of coefficients
are made after the cost baseline has been applied. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeneralMarks
open Polynomial Finset RTree StanleyM3.Disjoint
open MvPolynomial (pderiv)
open Obstruction (skipCost skipCost_coeff)
variable {a m s c k i : ℕ} {l h u v t : Multiset RTree} {x y : RTree}
variable {χ : R →ₐ[ℚ] R} {d : ℕ → ℕ} {S : Finset ℕ}

structure Data (χ : R →ₐ[ℚ] R) (k : ℕ) (t : Multiset RTree) (S : Finset ℕ) (d : ℕ → ℕ) :
    Prop where
  pure : ∀ i, Pure i (χ (p i))
  bound : ∀ i ∈ S, d i ≤ k
  baseline : ∀ x ∈ t, ∀ y ∈ t, X^k ∣ base χ (x.Q-y.Q)
  common : ∀ x ∈ t, ∀ y ∈ t, ∀ i ∈ S, X^(d i) ∣ base χ (pderiv i (x.Q-y.Q))
  higher : Higher (base χ).toRingHom t S

theorem Data.difference (w : Data χ k t S d) (z : ℕ → ℕ) (hx : x ∈ t) (hy : y ∈ t) :
    charge χ k S d z (x.Q-y.Q) =
      base χ (x.Q-y.Q) + X^k * ∑ i ∈ S, C (z i:R) * (C (p i) * (slope χ d i x-slope χ d i y)) := by
  rw [charge,w.higher.moved hx hy (pay_zero S _ z),mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hd := w.common _ hx _ hy _ hi
  rw [map_sub,map_sub] at hd
  rw [pay,ite_eq_left hi,map_sub,map_sub,skip_sub hd,price,slope,slope]
  rw [← mul_assoc (C _ * C _ * _),mul_assoc (C _ * C _),← pow_add,Nat.sub_add_cancel (w.bound i hi)]
  ring

/-- A single row fixes the common translation for every other row,
including all the higher terms in the independent marks. -/
theorem Data.normalized (w : Data χ k (l+h) S d) (q : M3.Pair a m s l h u v)
    (z : ℕ → ℕ) : ∃ B, ∀ x ∈ l+h, charge χ k S d z (M3.tailQ x) =
      B + X^k * pencil (bare χ k) S p (slope χ d) z x := by
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  refine ⟨charge χ k S d z (M3.tailQ y) - X^k*pencil (bare χ k) S p (slope χ d) z y,?_⟩
  intro x hx
  have hh := w.baseline x hx y hy'
  rw [map_sub] at hh
  have he : charge χ k S d z (M3.tailQ x) - charge χ k S d z (M3.tailQ y) =
      charge χ k S d z (x.Q-y.Q) := by
    rw [← map_sub,M3.tailQ,M3.tailQ,q.maximal _ hx,q.maximal _ hy',sub_sub_sub_cancel_right]
  rw [w.difference z hx hy',map_sub (base χ),skip_sub hh] at he
  simp only [mul_sub,sum_sub_distrib] at he
  unfold pencil bare
  linear_combination he

/-- Translation and moments for a general weight-preserving baseline.
Neither a bound on the number of marks in a monomial nor any
vanishing before specialization is required. -/
theorem alphamom (q : M3.Pair a m s l h u v) (w : Data χ k (l+h) S d) :
    Joint l h k m (bare χ k) S (slope χ d) := by
  apply polarize (b := p) (fun i _ => MvPolynomial.X_ne_zero i)
  intro z j hj
  obtain ⟨B,he⟩ := w.normalized q z
  exact normalized_power q (moved_graded w.pure S _ z) he hj

theorem from_alpha (q : Alpha a m s c k l h u v) (hp : ∀ i, Pure i (χ (p i)))
    (hb : ∀ i ∈ S, d i ≤ k)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, X^(d i) ∣ base χ (pderiv i (x.Q-y.Q)))
    (hh : Higher (base χ).toRingHom (l+h) S) : Joint l h k m (bare χ k) S (slope χ d) := by
  refine alphamom q.toPair ⟨hp,hb,?_,hc,hh⟩
  intro x hx y hy
  exact base_agree χ (q.failure.prefix.qagree q.toPair (by have := q.half; omega) hx hy)

end StanleyM3.GeneralMarks
