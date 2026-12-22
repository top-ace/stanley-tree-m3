module
public import StanleyM3.HFT.TwoClasses
public import Mathlib.Algebra.MvPolynomial.Nilpotent
@[expose] public section
noncomputable section
namespace StanleyM3.HFT

open RTree Polynomial High Unused
variable {x y z : RTree} {f : R} {r : ℕ}

theorem dvd_indices (hne : x ≠ y) (he : x.order = y.order) (hd : f ∣ x.P-y.P)
    (i : ℕ) (hi : i ∈ f.vars) : 1 ≤ i ∧ i ≤ x.order := by
  have hn : x.P - y.P ≠ 0 := sub_ne_zero.mpr (fun h => hne (P_injective h))
  have hm : i ∈ (x.P-y.P).vars := by
    obtain ⟨a,ea⟩ := hd
    rw [ea] at hn ⊢
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero,MvPolynomial.degreeOf_mul_eq
      (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
    have := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
    omega
  have h : cut x.order (x.P-y.P) = x.P-y.P := by
    rw [map_sub,cut_P x le_rfl,cut_P y he.ge]
  rw [← h,cut,MvPolynomial.aeval_eq_bind₁] at hm
  obtain ⟨k,_,hk⟩ := MvPolynomial.mem_vars_bind₁ _ _ hm
  split at hk
  · rename_i h
    simp [p] at hk
    exact hk.symm ▸ h
  simp at hk

theorem index_of_dvd (hne : x ≠ y) (he : x.order = y.order) (hi : Irreducible f)
    (hh : ∃ d, 0 < d ∧ Pure d f) (hd : f ∣ x.P - y.P) : ∃ r, Factor f r := by
  have hs : f.vars.Nonempty := by
    by_contra! h
    have e := MvPolynomial.vars_eq_empty_iff_eq_C.mp h
    have hn : f.coeff 0 ≠ 0 := fun hz => hi.ne_zero (by rw [e,hz,map_zero])
    exact hi.not_isUnit (e.symm ▸ (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C)
  exact ⟨_,hi,hh,Finset.max'_mem _ hs,fun i h =>
    ⟨(dvd_indices hne he hd i h).1, Finset.le_max' _ _ h⟩⟩

theorem all_indices (hf : Factor f r) (hne : x ≠ y) (he : x.order = y.order)
    (hd : f ∣ x.P-y.P) : ∃ z : RTree, z.order = r ∧ Associated f z.U := by
  by_contra! fail
  obtain ⟨_,j,l,m,b,hs,ha,hj⟩ := remaining hf hne he hd fail
  exact HFT.resultant hf b hs hj ha

theorem cut_coeff_one (f : R) (n : ℕ) :
    (cut 1 f).coeff (Finsupp.single 1 n) = f.coeff (Finsupp.single 1 n) := by
  induction f using MvPolynomial.induction_on generalizing n with
  | C a => simp [cut,MvPolynomial.algebraMap_eq]
  | add a b ha hb => simp [ha,hb]
  | mul_X f i h =>
    rw [map_mul,MvPolynomial.coeff_mul_X']
    by_cases hi : i = 1
    · subst i
      rw [cut_p (by decide) le_rfl,MvPolynomial.coeff_mul_X']
      cases n with
      | zero => simp
      | succ n =>
        rw [show Finsupp.single (1:ℕ) (n+1) = Finsupp.single 1 n + Finsupp.single 1 1 by
              rw [← Finsupp.single_add],add_tsub_cancel_right,h]
    have hz : cut 1 (p i) = 0 := by simp [cut,p,show ¬ (1 ≤ i ∧ i ≤ 1) by omega]
    rw [hz,mul_zero]
    simp [Finsupp.mem_support_iff,Ne.symm hi]

theorem cut_U_one (x : RTree) : cut 1 x.U = p 1 ^ x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [completion_sum _ le_rfl,map_sum,Finset.sum_eq_single_of_mem 1
      (Finset.mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le (node s).order_pos⟩)]
    · rw [map_mul,cut_p (by decide) le_rfl,L_eq,children_node,coeff_X_mul,
        coeff_zero_multiset_prod,map_multiset_prod,Multiset.map_map,Multiset.map_map,
        order_node,pow_succ',total]
      congr 1
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s h =>
        rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons,pow_add]
        simp only [Function.comp_apply,D_eq,coeff_add,core_zero,coeff_C_zero,zero_add,
          ih x (Multiset.mem_cons_self ..)]
        simpa only [Function.comp_apply,D_eq,coeff_add,core_zero,coeff_C_zero,zero_add] using congrArg (p 1^x.order * ·) (h (fun z hz => ih _ (Multiset.mem_cons_of_mem hz)))
    intro i hi hn
    have hi' := (Finset.mem_Ico.mp hi).1
    simp [cut,p,show ¬ (1 ≤ i ∧ i ≤ 1) by omega]

theorem pure_coeff_U (x : RTree) : x.U.coeff (Finsupp.single 1 x.order) = 1 := by
  rw [← cut_coeff_one,cut_U_one,MvPolynomial.coeff_X_pow,ite_eq_left rfl]

end StanleyM3.HFT
