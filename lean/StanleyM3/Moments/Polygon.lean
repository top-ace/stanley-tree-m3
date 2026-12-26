module
public import StanleyM3.Moments.PolygonSize
public import StanleyM3.Moments.PolygonGeometry
public import StanleyM3.Moments.Specialization

/-! ## Quadratic weights (Lemma polygon)

The classification is obtained over the original field. For the geometric
conclusion we construct a nonempty open set of rational specializations,
preserving every node, weight and coefficient through degree two. The
coordinate statement holds at every point of this set. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Polynomial Finset
variable {σ K : Type} [Field K] [Algebra (MvPolynomial σ ℚ) K]
variable [IsFractionRing (MvPolynomial σ ℚ) K] {m : ℕ}
variable {b : Fin m → K} {q : K[X]} {c : Fin m → ℚ} {x : σ → ℚ}

theorem specializes_alpha (h : ∀ i, Specializes x (b i) (c i))
    (hc : Function.Injective c) (i : Fin m) :
    Specializes x (alpha b i) (alpha c i) := by
  rw [alpha_prod,alpha_prod]
  apply Specializes.inv
  · exact specializes_prod (fun j _ => (h i).sub (h j))
  exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hc.ne (mem_erase.mp hj).1.symm)

theorem Quadratic.specialize (h : Quadratic b q)
    (hs : ∀ i, Specializes x (b i) (c i)) (hc : Function.Injective c)
    {r : Fin 3 → ℚ} (hr : ∀ j : Fin 3, Specializes x (q.coeff j.val) (r j)) :
    ∃ Q : ℚ[X], Quadratic c Q ∧ ∀ j : Fin 3, Specializes x (q.coeff j.val) (Q.coeff j.val) := by
  let Q : ℚ[X] := C (r 2) * X^2 + C (r 1) * X + C (r 0)
  refine ⟨Q,⟨h.size,hc,natDegree_quadratic_le,fun i => ?_⟩,fun j => ?_⟩
  · have h₀ : Specializes x (q.coeff 0) (r 0) := hr 0
    have h₁ : Specializes x (q.coeff 1) (r 1) := hr 1
    have h₂ : Specializes x (q.coeff 2) (r 2) := hr 2
    have he := (h₀.add (h₁.mul (hs i))).add (h₂.mul (hs i).square)
    rw [← h.eval_node] at he
    have hv := he.unique (specializes_alpha hs hc i).square
    simp only [Q,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    rw [← hv]
    ring
  have hq : Q.coeff j.val = r j := by
    fin_cases j <;> simp [Q]
  rw [hq]
  exact hr j

/-- Every valid rational specialization admits a genuinely regular
m-gon with the prescribed real and imaginary coordinates. -/
theorem polygon_rat_coordinates {Q : ℚ[X]} (h : Quadratic c Q) :
    PolygonCoordinates (algebraMap ℚ ℝ ∘ c) :=
  (h.map (algebraMap ℚ ℝ)).coordinates

/-- Genericity includes simultaneous avoidance of any further prescribed
nonzero polynomial. In particular, taking p = 1 exhibits a good point. -/
theorem Quadratic.generic (σ : Type) [Algebra (MvPolynomial σ ℚ) K]
    [IsFractionRing (MvPolynomial σ ℚ) K] (h : Quadratic b q) :
    ∃ g : MvPolynomial σ ℚ, g ≠ 0 ∧
      (∀ p : MvPolynomial σ ℚ, p ≠ 0 → ∃ x, MvPolynomial.eval x g ≠ 0 ∧ MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x g ≠ 0 → ∃ (c : Fin m → ℚ) (Q : ℚ[X]), Quadratic c Q ∧
        (∀ i, Specializes x (b i) (c i) ∧ Specializes x (alpha b i) (alpha c i)) ∧
        (∀ j : Fin 3, Specializes x (q.coeff j.val) (Q.coeff j.val)) ∧
        PolygonCoordinates (algebraMap ℚ ℝ ∘ c) := by
  obtain ⟨f,hf,hf'⟩ := generic_family σ b
  obtain ⟨g,hg,hg'⟩ := generic_family σ (fun p : Fin m × Fin m => b p.1 - b p.2)
  obtain ⟨k,hk,hk'⟩ := generic_family σ (fun j : Fin 3 => q.coeff j.val)
  have hfgk := mul_ne_zero (mul_ne_zero hf hg) hk
  refine ⟨f*g*k,hfgk,fun _ hp => avoid_zeros hfgk hp,fun x hx => ?_⟩
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at hx
  choose c hc _ using hf' x hx.1.1
  have hi : Function.Injective c := by
    intro i j he
    by_contra hn
    obtain ⟨u,hu,hu'⟩ := hg' x hx.1.2 (i,j)
    apply hu' (sub_ne_zero.mpr (h.inj.ne hn))
    exact (hu.unique ((hc i).sub (hc j))).trans (sub_eq_zero.mpr he)
  choose r hr _ using hk' x hx.2
  obtain ⟨Q,hQ,hs⟩ := h.specialize hc hi hr
  exact ⟨c,Q,hQ,fun i => ⟨hc i,specializes_alpha hc hi i⟩,hs,polygon_rat_coordinates hQ⟩

/-- The quadratic weights lemma over any purely transcendental field.
Both the squared weights and the nodes are specialized at the same point. -/
theorem polygon (σ : Type) [Algebra (MvPolynomial σ ℚ) K] [CharZero K]
    [IsFractionRing (MvPolynomial σ ℚ) K]
    (hm : 3 ≤ m) (hb : Function.Injective b) (hq : q.natDegree ≤ 2)
    (he : ∀ i, q.eval (b i) = (alpha b i)^2) :
    q.natDegree = 2 ∧ (m = 3 ∨ m = 4 ∨ m = 6) ∧
    ∃ g : MvPolynomial σ ℚ, g ≠ 0 ∧
      (∀ p : MvPolynomial σ ℚ, p ≠ 0 → ∃ x, MvPolynomial.eval x g ≠ 0 ∧ MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x g ≠ 0 → ∃ (c : Fin m → ℚ) (Q : ℚ[X]), Quadratic c Q ∧
        (∀ i, Specializes x (b i) (c i) ∧ Specializes x (alpha b i) (alpha c i)) ∧
        (∀ j : Fin 3, Specializes x (q.coeff j.val) (Q.coeff j.val)) ∧
        PolygonCoordinates (algebraMap ℚ ℝ ∘ c) := by
  have h : Quadratic b q := ⟨hm,hb,hq,he⟩
  obtain ⟨hd,hc⟩ := polygon_pure σ h
  exact ⟨hd,hc,h.generic σ⟩

end StanleyM3.Moments
