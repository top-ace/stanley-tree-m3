module
public import StanleyM3.Moments.Newton
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Vieta

/-! Conversion between power sums and monic polynomials whose roots are
the entries of a labelled list, with their multiplicities. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Finset Polynomial Lagrange
open scoped Classical
variable {A : Type*} [CommRing A] {m k : ℕ} {x y : Fin m → A}

def rootsPoly (x : Fin m → A) : A[X] := nodal univ x

theorem eval_rootsPoly (x : Fin m → A) (z : A) :
    (rootsPoly x).eval z = ∏ i, (z - x i) := by rw [rootsPoly,eval_nodal]

theorem rootsPoly_at (x : Fin m → A) (i : Fin m) : (rootsPoly x).eval (x i) = 0 :=
  eval_nodal_at_node (mem_univ i)

theorem rootsPoly_coeff (x : Fin m → A) (hk : k ≤ m) :
    (rootsPoly x).coeff k = (-1)^(m-k) * elem x (m-k) := by
  have h := Multiset.prod_X_sub_C_coeff (univ.val.map x) (k := k) (by simpa using hk)
  rw [Multiset.map_map,Multiset.card_map,Finset.card_val,card_univ,Fintype.card_fin] at h
  exact h

theorem rootsPoly_degree [Nontrivial A] (x : Fin m → A) : (rootsPoly x).natDegree = m := by
  rw [rootsPoly,natDegree_nodal,card_univ,Fintype.card_fin]

theorem rootsPoly_sub_degree [Nontrivial A] (hm : 0 < m) (x y : Fin m → A) :
    (rootsPoly x - rootsPoly y).natDegree < m := by
  by_cases he : rootsPoly x - rootsPoly y = 0
  · simpa [he] using hm
  rw [natDegree_lt_iff_degree_lt he,degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_sub]
  rcases hk.eq_or_lt with rfl|hlt
  · rw [rootsPoly_coeff x le_rfl,rootsPoly_coeff y le_rfl,Nat.sub_self,
      elem_zero,elem_zero,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by rw [rootsPoly_degree]; exact hlt),
    coeff_eq_zero_of_natDegree_lt (by rw [rootsPoly_degree]; exact hlt),sub_zero]

theorem power_of_elem (h : ∀ j ≤ k, elem x j = elem y j) : power x k = power y k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k.eq_zero_or_pos with rfl|hk
    · simp
    rw [newton_power x hk,newton_power y hk,h _ le_rfl]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    have hp := mem_antidiagonal.mp ha
    obtain ⟨h₁,h₂⟩ := Set.mem_Ioo.mp ha'
    have h₃ : a.2 < k := by omega
    rw [h _ h₂.le,ih a.2 h₃ (fun j hj => h j (hj.trans h₃.le))]

theorem powers_of_constant {a : A} (he : rootsPoly x - rootsPoly y = C a)
    (hk : k < m) : power x k = power y k := by
  apply power_of_elem
  intro j hj
  have hh := congrArg (fun P : A[X] => P.coeff (m-j)) he
  change (_ - _ : A[X]).coeff (m-j) = (C a).coeff (m-j) at hh
  rw [coeff_sub,rootsPoly_coeff x (by omega),rootsPoly_coeff y (by omega),
    Nat.sub_sub_self (by omega),coeff_C,ite_eq_right (by omega),sub_eq_zero] at hh
  exact (isUnit_one.neg.pow j).mul_right_inj.mp hh

variable [Algebra ℚ A] [Nontrivial A]

theorem constant_of_powers (h : ∀ j < m, power x j = power y j) :
    ∃ a : A, rootsPoly x - rootsPoly y = C a := by
  refine ⟨(rootsPoly x - rootsPoly y).coeff 0,?_⟩
  ext k
  rw [coeff_C]
  by_cases hk : k = 0
  · rw [hk,ite_eq_left rfl]
  rw [ite_eq_right hk,coeff_sub]
  rcases le_or_gt k m with hkm|hkm
  · have he : elem x (m-k) = elem y (m-k) :=
      elem_of_power (fun j hj => h j (by omega))
    rw [rootsPoly_coeff x hkm,rootsPoly_coeff y hkm,he,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by rw [rootsPoly_degree]; exact hkm),
    coeff_eq_zero_of_natDegree_lt (by rw [rootsPoly_degree]; exact hkm),sub_zero]

/-- One common root supplies the otherwise missing last moment. -/
theorem last_power_of_common (h : ∀ j < m, power x j = power y j)
    {i k : Fin m} (he : x i = y k) : power x m = power y m := by
  obtain ⟨a,ha⟩ := constant_of_powers h
  have h₀ := congrArg (eval (x i)) ha
  simp only [eval_sub,rootsPoly_at,eval_C] at h₀
  rw [he,rootsPoly_at,sub_zero] at h₀
  rw [← h₀,map_zero,sub_eq_zero] at ha
  refine power_of_elem fun j hj => ?_
  have hh := congrArg (fun P : A[X] => P.coeff (m-j)) ha
  change (rootsPoly x).coeff (m-j) = (rootsPoly y).coeff (m-j) at hh
  rw [rootsPoly_coeff x (by omega),rootsPoly_coeff y (by omega),Nat.sub_sub_self hj] at hh
  exact (isUnit_one.neg.pow j).mul_right_inj.mp hh

end StanleyM3.Moments
