module
public import StanleyM3.Pairing.MomentSpace
public import Mathlib.Tactic.LinearCombination

/-! If multiplication by one coordinate preserves the affine plane, all
of its power sums agree. Hence every value occurs on both sides. The
other coordinate separates the sides and forces the first one constant. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Module Submodule Polynomial
variable {K : Type} [Field K] {m i j n d b : ℕ}

variable {x y u v : Vec K m}
variable [Algebra ℚ K]

theorem balanced_values (h : ∀ n ≤ m, contrast K m (u^n) = 0) :
    (∀ i, ∃ j, u (.inl i) = u (.inr j)) ∧ (∀ j, ∃ i, u (.inl i) = u (.inr j)) := by
  classical
  let l := fun i => u (.inl i)
  let r := fun i => u (.inr i)
  have hp (n) (hn : n ≤ m) : Moments.power l n = Moments.power r n := by
    have he := h n hn
    simpa only [contrast,LinearMap.coe_mk,AddHom.coe_mk,Pi.pow_apply,sub_eq_zero,
      Moments.power,l,r] using he
  have he : Moments.rootsPoly l = Moments.rootsPoly r := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    by_cases hi : i ≤ m
    · rw [Moments.rootsPoly_coeff _ hi,Moments.rootsPoly_coeff _ hi,
        Moments.elem_of_power (x := l) (y := r) (fun j hj => hp j (hj.trans (Nat.sub_le m i)))]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [Moments.rootsPoly_degree];omega),
      coeff_eq_zero_of_natDegree_lt (by rw [Moments.rootsPoly_degree];omega)]
  constructor
  · intro i
    have hz := Moments.rootsPoly_at l i
    rw [he,Moments.eval_rootsPoly,Finset.prod_eq_zero_iff] at hz
    obtain ⟨j,_,hj⟩ := hz
    exact ⟨j,sub_eq_zero.mp hj⟩
  intro j
  have hz := Moments.rootsPoly_at r j
  rw [← he,Moments.eval_rootsPoly,Finset.prod_eq_zero_iff] at hz
  obtain ⟨i,_,hi⟩ := hz
  exact ⟨i,(sub_eq_zero.mp hi).symm⟩

theorem top_contrast (hm : 0 < m) (ha : Apart x) (hv : Vanish x y (m-1)) :
    contrast K m (x^m) ≠ 0 := by
  intro h0
  have h (n) (hn : n ≤ m) : contrast K m (x^n) = 0 := by
    rcases hn.eq_or_lt with rfl|h
    · exact h0
    simpa using hv n 0 (by omega)
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨j,he⟩ := (balanced_values h).1 i
  exact ha i j he

omit [Algebra ℚ K] in
theorem plane_shift (x y : Vec K m) (c : K) :
    affinePlane x (y-c • x) = affinePlane x y := by
  ext z
  rw [plane_mem,plane_mem]
  constructor
  · rintro ⟨a,b,d,rfl⟩
    refine ⟨a,b-a*c,d,?_⟩
    rw [smul_sub,smul_smul,sub_smul]
    abel
  rintro ⟨a,b,d,rfl⟩
  refine ⟨a,b+a*c,d,?_⟩
  rw [smul_sub,smul_smul,add_smul]
  abel

omit [Algebra ℚ K] in
theorem plane_algebra (hx : x*y ∈ affinePlane x y) (hy : y^2 ∈ affinePlane x y)
    (hu : u ∈ affinePlane x y) : u*y ∈ affinePlane x y := by
  obtain ⟨a,b,c,rfl⟩ := plane_mem.mp hu
  rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,one_mul,← sq]
  exact add_mem (add_mem (Submodule.smul_mem _ a hy) (Submodule.smul_mem _ b hx))
    (Submodule.smul_mem _ c (second_plane _ _))

theorem closed_affine (ha : Apart x) (hm : ∀ u ∈ affinePlane x y, contrast K m u = 0)
    (hx : x*y ∈ affinePlane x y) (hy : y^2 ∈ affinePlane x y) :
    y ∈ affineLine x := by
  have hp (n : ℕ) : y^n ∈ affinePlane x y := by
    induction n with
    | zero => rw [pow_zero]; exact base_plane _ _
    | succ n ih => rw [pow_succ]; exact plane_algebra hx hy ih
  have hb := balanced_values (m := m) (u := y) (fun n _ => hm _ (hp n))
  obtain ⟨a,b,c,he⟩ := plane_mem.mp hx
  have hv (i j) (h : y (.inl i) = y (.inr j)) : y (.inl i) = b := by
    have h₁ := congrFun he (Sum.inl i)
    have h₂ := congrFun he (Sum.inr j)
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,Pi.mul_apply,smul_eq_mul,← h] at h₁ h₂
    apply mul_left_cancel₀ (sub_ne_zero.mpr (ha i j))
    linear_combination h₂-h₁
  apply line_mem.mpr
  refine ⟨0,b,?_⟩
  funext z
  simp only [zero_smul,zero_add,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  cases z with
  | inl i =>
    obtain ⟨j,h⟩ := hb.1 i
    exact (hv i j h).symm
  | inr j =>
    obtain ⟨i,h⟩ := hb.2 j
    exact (hv i j h).symm.trans h

end StanleyM3.Pairing

