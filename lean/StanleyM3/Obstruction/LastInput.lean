module
public import StanleyM3.Obstruction.CoreEval
public import StanleyM3.Obstruction.Descent
public import StanleyM3.Moments.PolygonSize

/-! If the last column had a nonzero antisymmetric part, the cost
of the first cross product would be exactly m. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open Moments (alpha Quadratic)
open MvPolynomial (pderiv)
variable {g : Candidates} {A β γ : ℚ}

/-- The non-affine alternative supplied by the ratios lemma. -/
structure Skew (g : Candidates) (A β γ : ℚ) : Prop where
  nonzero : γ ≠ 0
  form : ∀ i, g.leftLast i = A + β*g.b i + γ*alpha g.b i ∧
    g.rightLast i = A + β*g.b i - γ*alpha g.b i
  polygon : ∃ Q, Quadratic g.b Q

namespace Candidates
variable (g : Candidates)

abbrev last (σ : Bool) (i : Fin g.m) := countsAt g.r (g.branch σ i)
abbrev f (σ : Bool) (i : Fin g.m) := lin g (g.branch σ i)
abbrev M (σ : Bool) (i : Fin g.m) := row g.lastCost 2 (g.branch σ i)
abbrev P (σ : Bool) := ∏ i : Fin g.m, (X+C (g.f σ i))
abbrev omitAt (σ : Bool) (i : Fin g.m) :=
  ∏ j ∈ g.others i, (X+C (g.f σ j))
abbrev W (σ : Bool) (i : Fin g.m) := (g.omitAt σ i).coeff 1

theorem f_form (σ : Bool) (i : Fin g.m) :
    g.f σ i = sc (g.b i) * (p g.k * (1+p g.z)) + sc (g.last σ i) * p g.r := by
  have he : g.b i = (Path.number (g.branch σ i) g.k : ℚ) := by
    cases σ
    · exact (g.left_label i).symm
    exact (g.right_label i).symm
  simp only [f,lin,he,sc,map_natCast,last,countsAt]

theorem f_z (σ : Bool) (i : Fin g.m) :
    pderiv g.z (g.f σ i) = sc (g.b i) * p g.k := by
  have h₁ := (g.kr.trans g.rz).ne
  have h₂ := g.rz.ne
  simp [g.f_form,p,MvPolynomial.pderiv_X_of_ne h₁,MvPolynomial.pderiv_X_of_ne h₂]

theorem f_r (σ : Bool) (i : Fin g.m) :
    pderiv g.r (g.f σ i) = sc (g.last σ i) := by
  simp [g.f_form,p,MvPolynomial.pderiv_X_of_ne g.kr.ne,
    MvPolynomial.pderiv_X_of_ne g.rz.ne.symm]

theorem f_other (σ : Bool) (i : Fin g.m) {v : ℕ} (hv : g.r < v) (hz : v ≠ g.z) :
    pderiv v (g.f σ i) = 0 := by
  simp [g.f_form,p,MvPolynomial.pderiv_X_of_ne (g.kr.trans hv).ne,
    MvPolynomial.pderiv_X_of_ne hv.ne,MvPolynomial.pderiv_X_of_ne hz.symm]

end Candidates

namespace Skew
variable (h : Skew g A β γ)
include h

theorem different (i : Fin g.m) : g.leftLast i ≠ g.rightLast i := by
  intro he
  rw [(h.form i).1,(h.form i).2] at he
  apply mul_ne_zero h.nonzero (Moments.alpha_ne g.b_inj i)
  linear_combination he/2

theorem separate (i j : Fin g.m) : g.f true j ≠ g.f false i := by
  intro he
  have hk := congrArg (pderiv g.z) he
  rw [g.f_z,g.f_z] at hk
  have hji := g.b_inj (MvPolynomial.C_injective ℕ ℚ (mul_right_cancel₀
    (show p g.k ≠ 0 from MvPolynomial.X_ne_zero _) hk))
  subst j
  have hr := congrArg (pderiv g.r) he
  rw [g.f_r,g.f_r] at hr
  exact h.different i (MvPolynomial.C_injective ℕ ℚ hr.symm)

theorem full (u : g.Run g.lastCost) : u.t = g.m := by
  let i := g.first
  let D (j : Fin g.m) := u.A true j - u.A false i
  have hd (j) : X^1 ∣ D j := by
    apply (HighCol.at_one _).dvd
    simp only [D,coeff_sub]
    have he := (u.A_zero true j).trans (u.A_zero false i).symm
    rw [coeff_neg,coeff_neg,neg_inj] at he
    exact sub_eq_zero.mpr he
  have hn (j) : (skipCost 1 (D j)).coeff 0 ≠ 0 := by
    simp only [skipCost_coeff,D,coeff_sub]
    exact (g.last_direction.difference (g.left i) (g.right j)).trans_ne
      (sub_ne_zero.mpr (h.separate i j))
  have he : u.F.eval (-u.A false i) = X^g.m * (-(∏ j, skipCost 1 (D j))) := by
    have h₀ : (∏ j, (u.A false j + -u.A false i)) = 0 :=
      prod_eq_zero (mem_univ i) (add_neg_cancel _)
    have hp : (∏ j, D j) = ∏ j, X^1 * skipCost 1 (D j) :=
      prod_congr rfl fun j _ => (skipCost_restore (hd j)).symm
    rw [u.F_eval,h₀,zero_sub]
    simp only [← sub_eq_add_neg]
    change -(∏ j, D j) = _
    rw [hp,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_one,mul_neg]
  have ht := u.F_at false i
  rw [he] at ht
  rw [← ht.order u.F_ne,natTrailingDegree_mul (by simp) (neg_ne_zero.mpr
    (HighCol.at_zero _ |>.nonzero (by rw [product_0]; exact prod_ne_zero_iff.mpr fun j _ => hn j)))]
  simp only [natTrailingDegree_neg,natTrailingDegree_X_pow]
  have hz := (HighCol.at_zero (∏ j, skipCost 1 (D j))).order
    (by rw [product_0]; exact prod_ne_zero_iff.mpr fun j _ => hn j)
  rw [hz,Nat.add_zero]

end Skew
end StanleyM3.Obstruction
