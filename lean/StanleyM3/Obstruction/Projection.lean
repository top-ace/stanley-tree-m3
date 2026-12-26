module
public import StanleyM3.Obstruction.Monomial

/-! Exact coefficient transport under a substitution of two variables
by scalars in an extension ring. All other labels stay independent. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Finset
open scoped Classical
variable {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
variable {a z d i : ℕ} {ν μ : Exp}

def bare (a z : ℕ) (ν : Exp) : Prop := ν a = 0 ∧ ν z = 0

def tag (a z : ℕ) (ν : Exp) (x y : ℕ) : Exp :=
  ν + Finsupp.single a x + Finsupp.single z y

theorem tag_a (haz : a ≠ z) (hν : bare a z ν) (x y : ℕ) :
    tag a z ν x y a = x := by simp [tag,haz,hν.1]

theorem tag_z (haz : a ≠ z) (hν : bare a z ν) (x y : ℕ) :
    tag a z ν x y z = y := by simp [tag,haz.symm,hν.2]

theorem tag_eq (haz : a ≠ z) (hν : bare a z ν) (hμ : bare a z μ) (x y x' y' : ℕ) :
    tag a z ν x y = tag a z μ x' y' ↔ ν = μ ∧ x = x' ∧ y = y' := by
  constructor
  · intro h
    have hx := (tag_a haz hν x y).symm.trans ((congrFun (congrArg DFunLike.coe h) a).trans
      (tag_a haz hμ x' y'))
    have hy := (tag_z haz hν x y).symm.trans ((congrFun (congrArg DFunLike.coe h) z).trans
      (tag_z haz hμ x' y'))
    subst x' y'
    exact ⟨add_right_cancel (add_right_cancel h),rfl,rfl⟩
  rintro ⟨rfl,rfl,rfl⟩
  rfl

theorem tag_decompose (haz : a ≠ z) (ν : Exp) :
    ∃ μ : Exp, bare a z μ ∧ ν = tag a z μ (ν a) (ν z) := by
  refine ⟨(ν.erase a).erase z,⟨by simp [Finsupp.erase_ne haz],by simp⟩,?_⟩
  ext j
  by_cases ha : j = a
  · subst j
    simp [tag,haz,Finsupp.erase_ne]
  by_cases hz : j = z
  · subst j
    simp [tag,haz.symm]
  simp [tag,Finsupp.erase_ne ha,Finsupp.erase_ne hz,ha,hz]

def projectPair (a z : ℕ) (x y : A) :
    MvPolynomial ℕ B →ₐ[B] MvPolynomial ℕ A :=
  MvPolynomial.aeval fun j =>
    if j = a then MvPolynomial.C x else if j = z then MvPolynomial.C y else MvPolynomial.X j

theorem projectPair_X (x y : A) (j : ℕ) :
    projectPair a z x y (MvPolynomial.X j : MvPolynomial ℕ B) =
      if j = a then MvPolynomial.C x else if j = z then MvPolynomial.C y else MvPolynomial.X j :=
  MvPolynomial.aeval_X _ _

theorem projectPair_clean (h : bare a z ν) (x y : A) (c : B) :
    projectPair a z x y (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial ν (algebraMap B A c) := by
  induction ν using Finsupp.induction with
  | zero =>
    rw [← MvPolynomial.C_apply,← MvPolynomial.C_apply]
    simp [projectPair]
  | single_add j n μ _ hn ih =>
    have ha : j ≠ a := by
      rintro rfl
      have := h.1
      simp [hn] at this
    have hz : j ≠ z := by
      rintro rfl
      have := h.2
      simp [hn] at this
    have hμ : bare a z μ := by simpa [bare,ha,hz] using h
    rw [MvPolynomial.monomial_single_add,map_mul,map_pow,projectPair_X,ite_eq_right ha,
      ite_eq_right hz,ih hμ,MvPolynomial.monomial_single_add]

theorem projectPair_tag (haz : a ≠ z) (h : bare a z ν) (x y : A) (c : B) (j k : ℕ) :
    projectPair a z x y (MvPolynomial.monomial (tag a z ν j k) c) =
      MvPolynomial.monomial ν (algebraMap B A c * x^j * y^k) := by
  rw [tag,MvPolynomial.monomial_add_single,MvPolynomial.monomial_add_single,
    map_mul,map_mul,map_pow,map_pow,projectPair_X,projectPair_X,ite_eq_left rfl,
    ite_eq_right haz.symm,ite_eq_left rfl,projectPair_clean h,← map_pow,← map_pow,
    mul_comm _ (MvPolynomial.C (x^j)),MvPolynomial.C_mul_monomial,mul_comm (x^j),
    mul_comm _ (MvPolynomial.C (y^k)),MvPolynomial.C_mul_monomial,mul_comm (y^k)]

/-- Additive facts can be checked on the monomials actually occurring in f. -/
theorem monomial_check {f : MvPolynomial ℕ B} {P : MvPolynomial ℕ B → Prop}
    (hz : P 0) (ha : ∀ f g, P f → P g → P (f+g))
    (hm : ∀ ν ∈ f.support, P (MvPolynomial.monomial ν (f.coeff ν))) : P f := by
  rw [MvPolynomial.as_sum f]
  exact Finset.sum_induction _ _ ha hz hm

def select (a z : ℕ) (x y : A) (ν : Exp) (f : MvPolynomial ℕ B) (d : ℕ) : A :=
  ∑ i ∈ range (d+1), algebraMap B A (f.coeff (tag a z ν (d-i) i)) * x^(d-i) * y^i

theorem select_monomial (haz : a ≠ z) (hν : bare a z ν) (hμ : bare a z μ)
    (x y : A) (c : B) (j k d : ℕ) :
    select a z x y ν (MvPolynomial.monomial (tag a z μ j k) c) d =
    if μ = ν ∧ j+k = d then algebraMap B A c * x^j * y^k else 0 := by
  unfold select
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    rw [Finset.sum_eq_single_of_mem k (mem_range.mpr (by omega)),Nat.add_sub_cancel,
      MvPolynomial.coeff_monomial,ite_eq_left rfl]
    intro i _ hi
    rw [MvPolynomial.coeff_monomial,ite_eq_right (by rw [tag_eq haz hμ hμ]; exact fun h => hi h.2.2.symm),
      map_zero,zero_mul,zero_mul]
  rename_i h
  apply sum_eq_zero
  intro i hi
  rw [MvPolynomial.coeff_monomial,ite_eq_right, map_zero,zero_mul,zero_mul]
  rw [tag_eq haz hμ hν]
  have := mem_range.mp hi
  exact fun he => h ⟨he.1,by omega⟩

theorem select_add (a z : ℕ) (x y : A) (ν : Exp) (f g : MvPolynomial ℕ B) (d : ℕ) :
    select a z x y ν (f+g) d = select a z x y ν f d + select a z x y ν g d := by
  simp only [select,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add,add_mul,sum_add_distrib]

theorem projectPair_coeff (haz : a ≠ z) (hν : bare a z ν)
    (x y : A) (f : MvPolynomial ℕ B) (m : ℕ)
    (hbound : ∀ j k, f.coeff (tag a z ν j k) ≠ 0 → j+k ≤ m) :
    (projectPair a z x y f).coeff ν =
      ∑ d ∈ range (m+1), select a z x y ν f d := by
  apply monomial_check (f := f)
  · simp [select]
  · intro f g hf hg
    simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,select_add,sum_add_distrib,hf,hg]
  intro μ hμ
  obtain ⟨u,hu,he⟩ := tag_decompose haz μ
  have hne := MvPolynomial.mem_support_iff.mp hμ
  generalize hk : μ a = k at he
  generalize hj : μ z = j at he
  rw [he,projectPair_tag haz hu,MvPolynomial.coeff_monomial]
  simp_rw [select_monomial haz hν hu]
  by_cases hn : u = ν
  · subst u
    have hb := hbound k j (by rw [← he]; exact hne)
    simp [Finset.sum_ite_eq,mem_range.mpr (show k+j < m+1 by omega)]
  simp [hn]

theorem projectPair_clean_coeff {x y : A} {f : MvPolynomial ℕ B} (haz : a ≠ z)
    (hf : (projectPair a z x y f).coeff ν ≠ 0) : bare a z ν := by
  by_contra hn
  apply hf
  apply monomial_check (f := f)
  · simp
  · intro f g h₁ h₂
    simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,h₁,h₂,add_zero]
  intro μ _
  obtain ⟨u,hu,he⟩ := tag_decompose haz μ
  have hne : u ≠ ν := by rintro rfl; exact hn hu
  rw [he,projectPair_tag haz hu,MvPolynomial.coeff_monomial,ite_eq_right hne]

theorem projectPair_source {x y : A} {f : MvPolynomial ℕ B} (haz : a ≠ z)
    (hf : (projectPair a z x y f).coeff ν ≠ 0) :
    ∃ j k, f.coeff (tag a z ν j k) ≠ 0 := by
  by_contra! hn
  apply hf
  rw [projectPair_coeff haz (projectPair_clean_coeff haz hf) x y f 0
    (fun j k he => (he (hn j k)).elim)]
  simp [select,hn]

theorem select_zero (x y : A) {f : MvPolynomial ℕ B}
    (h : ∀ i ≤ d, f.coeff (tag a z ν (d-i) i) = 0) : select a z x y ν f d = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)),map_zero,zero_mul,zero_mul]

theorem projectPair_homogeneous (haz : a ≠ z) (hν : bare a z ν)
    (x y : A) (f : MvPolynomial ℕ B) (m : ℕ)
    (hbound : ∀ j k, f.coeff (tag a z ν j k) ≠ 0 → j+k = m) :
    (projectPair a z x y f).coeff ν = select a z x y ν f m := by
  rw [projectPair_coeff haz hν x y f m (fun j k h => (hbound j k h).le),
    sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_self m))]
  intro d _ hd
  apply select_zero
  intro i hi
  by_contra hn
  exact hd ((Nat.sub_add_cancel hi).symm.trans (hbound _ _ hn))

end StanleyM3.Obstruction
