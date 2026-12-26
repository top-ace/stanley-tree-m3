module
public import StanleyM3.Obstruction.ChannelBook

/-! Properties of a diagonal coefficient used by the two-degree argument.
The linear z term is supported away from P and U. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {w : Window} {c : ℕ → ℕ} {t m j : ℕ} {ν : Exp} {f : R} {β : ℚ}

/-- A diagonal coefficient with only one possible free z factor. -/
structure Block (w : Window) (f : R) : Prop where
  bound : MarkBound w 1 f
  noX : ∀ ν : Exp, f.coeff ν ≠ 0 → ν w.a = 0
  onlyLow : ∀ ν : Exp, clean w ν → f.coeff (ν + Finsupp.single (w.a-w.k) 1) ≠ 0 →
    bare w.k w.r ν ∧ orig ν ≤ w.k

theorem Block.root_value (h : Block w f) (hν : clean w ν) :
    (rootMap w f).coeff ν = C (f.coeff ν) +
      C (f.coeff (ν+Finsupp.single (w.a-w.k) 1)) * (X-1) := by
  have hx : pick w ν f 1 0 = 0 := by
    by_contra hn
    have he := h.noX (marked w ν 1 0) hn
    rw [marked_x hν] at he
    exact one_ne_zero he
  have hz : pick w ν f 1 1 = f.coeff (ν+Finsupp.single (w.a-w.k) 1) := by simp [pick,marked]
  rw [h.bound.value hν]
  simp [sum_range_succ,piece,term,hx,hz,pick_zero]

theorem Block.degree (h : Block w f) (hν : clean w ν) :
    ((rootMap w f).coeff ν).natDegree ≤ 1 := by
  rw [h.root_value hν]
  exact natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by rw [← C_1,natDegree_X_sub_C]))

theorem Block.linear (h : Block w f) (hν : clean w ν) :
    ((rootMap w f).coeff ν).coeff 1 = f.coeff (ν+Finsupp.single (w.a-w.k) 1) := by
  rw [h.root_value hν]
  rw [coeff_add,coeff_C,ite_eq_right (by decide),zero_add,coeff_C_mul,coeff_sub,
    coeff_X_one,coeff_one,ite_eq_right (by decide),sub_zero,mul_one]

theorem Block.point (h : Block w f) (hν : clean w ν) :
    ((rootMap w f).coeff ν).eval 1 = f.coeff ν := by
  rw [h.root_value hν]
  simp

theorem Block.root_ne (h : Block w f) (hf : f ≠ 0) : rootMap w f ≠ 0 := by
  obtain ⟨μ,hμ⟩ := MvPolynomial.ne_zero_iff.mp hf
  obtain ⟨ν,hν,he⟩ := tag_decompose w.diff μ
  have hv := h.bound μ hμ
  have hx := h.noX μ hμ
  have hn : clean w ν := hν
  intro hz
  rcases show μ (w.a-w.k) = 0 ∨ μ (w.a-w.k) = 1 by omega with hi|hi
  · have hu := h.point hn
    simp [hz] at hu
    rw [hx,hi,tag] at he
    simp only [Finsupp.single_zero,add_zero] at he
    exact hμ (he.symm ▸ hu.symm)
  have hu := h.linear hn
  simp [hz] at hu
  rw [hx,hi,tag,Finsupp.single_zero,add_zero] at he
  exact hμ (he.symm ▸ hu.symm)

theorem UnitCosts.gather_ne (hc : UnitCosts w c) (hf : HasCost c t f)
    (hβ : β ≠ 0) (he : rootMap w f ≠ 0) : gather w β f ≠ 0 := by
  obtain ⟨μ,hμ⟩ := MvPolynomial.ne_zero_iff.mp he
  obtain ⟨ν,hν,hv⟩ := tag_decompose w.kne μ
  let i := μ w.k
  let j := μ w.r
  have hn : (rootMap w f).coeff (tag w.k w.r ν i j) ≠ 0 := hv ▸ hμ
  have hm : Finsupp.weight c ν + (i+j) = t := by rw [← add_assoc]; exact hc.tag_weight hf hn
  have hfree := projectPair_clean_coeff w.diff hn
  unfold bare tag at hfree
  simp only [Finsupp.add_apply,Nat.add_eq_zero_iff] at hfree
  have hg : eligible w ν := ⟨⟨hfree.1.1.1,hfree.2.1.1⟩,hν⟩
  have hq : ((gather w β f).coeff ν).coeff j ≠ 0 := by
    rw [hc.channel_coeff hf hg hm,ite_eq_left (by omega),Nat.add_sub_cancel]
    exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hβ))) hn
  intro hz
  exact hq (by simp [hz])

theorem Block.fixed (h : Block w f) (hν : eligible w ν)
    {i j : ℕ} (hi : 0 < i+j) :
    (rootMap w f).coeff (tag w.k w.r ν i j) =
      C (f.coeff (tag w.k w.r ν i j)) := by
  rw [h.root_value (hν.clean_tag _ _)]
  have hh : f.coeff (tag w.k w.r ν i j + Finsupp.single (w.a-w.k) 1) = 0 := by
    by_contra hn
    have he := (h.onlyLow _ (hν.clean_tag i j) hn).1
    have h₁ := he.1
    have h₂ := he.2
    rw [tag_a w.kne hν.2] at h₁
    rw [tag_z w.kne hν.2] at h₂
    omega
  rw [hh,map_zero,zero_mul,add_zero]

/-- Specializing y=1 in the projected polynomial leaves its v coefficients
equal to the ordinary monomial coefficients times powers of β⁻¹. -/
def flat (w : Window) (β : ℚ) (ν : Exp) (f : R) :=
  ((gather w β f).coeff ν).map (evalRingHom (1:ℚ))

theorem Block.flat_coeff (h : Block w f) (hc : UnitCosts w c) (hf : HasCost c t f)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = t) (β : ℚ) (j : ℕ) :
    (flat w β ν f).coeff j =
      if j ≤ m then β⁻¹^j * f.coeff (tag w.k w.r ν (m-j) j) else 0 := by
  rw [flat,coeff_map,hc.channel_coeff hf hν hm]
  split
  · rw [coe_evalRingHom,eval_mul,eval_C,h.point (hν.clean_tag _ _)]
  exact map_zero _

theorem Block.flat_bound (h : Block w f) (hc : UnitCosts w c) (hf : HasCost c t f)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = t) (β : ℚ) :
    (flat w β ν f).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [h.flat_coeff hc hf hν hm,ite_eq_right hi.not_ge]

theorem Block.flat_positive (h : Block w f) (hc : UnitCosts w c) (hf : HasCost c t f)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = t) (hp : 0 < m) (β : ℚ) :
    (gather w β f).coeff ν = (flat w β ν f).map C := by
  ext j
  rw [coeff_map,h.flat_coeff hc hf hν hm,hc.channel_coeff hf hν hm]
  split
  · rw [h.fixed hν (by omega),map_mul]
  rw [map_zero]

theorem UnitCosts.flat_zero (h : UnitCosts w c) (hf : HasCost c t f)
    (hν : eligible w ν) (hm : Finsupp.weight c ν = t) (β : ℚ) :
    (gather w β f).coeff ν = C ((rootMap w f).coeff ν) := by
  ext j
  rw [h.channel_coeff hf hν (m := 0) hm,coeff_C]
  cases j <;> simp [tag]

end StanleyM3.Obstruction
