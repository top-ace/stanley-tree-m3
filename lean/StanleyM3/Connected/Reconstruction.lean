module
public import StanleyM3.Connected.Geometry

/-! Rooted reconstruction by Eisenstein at z. The prefix criterion recovers
a smaller forest even when the layer of its full weight is unavailable. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree HFT.High

theorem branch_mod (x : RTree) :
    (branch x).map (evalRingHom (0:ℚ)) = X^x.order := by
  have e : (evalRingHom (0:ℚ)).comp geo = aug := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [geo,aug,barR]
    · intro i; simp [geo,aug,barR]
  rw [branch_eq,Polynomial.map_map,e,aug_D]

theorem branch_irreducible (x : RTree) : Irreducible (branch x) := by
  have hd : (branch x).degree = (x.order : WithBot ℕ) := by
    rw [degree_eq_natDegree (branch_monic x).ne_zero,branch_degree]
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (X_ne_zero : (X : ℚ[X]) ≠ 0)).mpr prime_X)
  · rw [(branch_monic x).leadingCoeff,Ideal.mem_span_singleton]
    exact fun h => prime_X.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hd] at hn
    have hlt : n < x.order := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton,X_dvd_iff,coeff_zero_eq_eval_zero]
    change evalRingHom 0 _ = _
    rw [← coeff_map,branch_mod,coeff_X_pow,ite_eq_right hlt.ne]
  · rw [hd]; exact_mod_cast x.order_pos
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro h
    have he := h 1 (by decide)
    rw [branch_zero,coeff_X_one] at he
    exact one_ne_zero he
  · exact (branch_monic x).isPrimitive

theorem S_injective : Function.Injective S := by
  intro x
  induction x using RTree.induction with
  | h s ih =>
    intro y h
    rw [S_node,S_eq] at h
    have hp (t : Multiset RTree) : ∀ a ∈ t.map branch, Prime a := by
      intro a ha
      obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp ha
      exact (branch_irreducible z).prime
    have hs := mul_left_cancel₀ X_ne_zero h
    have ht := Multiset.rel_map.mp (prime_factors_unique (hp s) (hp y.children)
      (by rw [show (s.map branch).prod = (y.children.map branch).prod from hs]
          exact Associated.refl _))
    have he : s = y.children := Multiset.rel_eq.mp (ht.mono fun a ha b _ e =>
      ih a ha (add_left_cancel (eq_of_monic_of_associated (branch_monic a) (branch_monic b) e)))
    rw [he,node_children]

theorem branchProduct_injective : Function.Injective branchProduct := by
  intro s t e
  have h : node s = node t := S_injective (by rw [S_node,S_node,e])
  simpa using congrArg children h

theorem branchProduct_coeff (s : Multiset RTree) {i : ℕ} (hi : i ≤ total s) :
    (branchProduct s).coeff i = geo (layer (forest s) (total s-i)) := by
  rw [branchProduct_eq,← forest_D,coeff_map,coeff_reflect,revAt_le hi]
  rfl

/-- Evaluation at 1-z supplies the missing constant coefficient of the
reflected product. All positive coefficients are in the prescribed prefix. -/
theorem forest_prefix_geo {l h : Multiset RTree} (ht : total l = total h)
    (he : ∀ i < total l, geo (layer (forest l) i) = geo (layer (forest h) i)) :
    l = h := by
  have hd : (branchProduct l - branchProduct h).natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub,sub_eq_zero]
    by_cases hv : i ≤ total l
    · rw [branchProduct_coeff l hv,branchProduct_coeff h (hv.trans_eq ht),← ht]
      exact he _ (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [branchProduct_degree]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [branchProduct_degree]; omega)]
  have h0 := congrArg (eval (1-X : ℚ[X])) (eq_C_of_natDegree_eq_zero hd)
  rw [eval_sub,branchProduct_mass,branchProduct_mass,sub_self,eval_C] at h0
  apply branchProduct_injective
  rw [← sub_eq_zero,eq_C_of_natDegree_eq_zero hd,← h0,map_zero]

theorem forest_prefix {l h : Multiset RTree} (ht : total l = total h)
    (he : ∀ i < total l, layer (forest l) i = layer (forest h) i) : l = h :=
  forest_prefix_geo ht fun i hi => congrArg geo (he i hi)

/-- K of the connected-set test, with maximum branches s,t and
smaller branches l,h on the respective sides. -/
def K (s t l h : Multiset RTree) :=
  branchProduct (s+l) - branchProduct (t+h)

theorem K_ne {s t l h : Multiset RTree} (hne : node (s+l) ≠ node (t+h)) :
    K s t l h ≠ 0 :=
  fun e => hne (congrArg node (branchProduct_injective (sub_eq_zero.mp e)))

theorem S_sub (s t l h : Multiset RTree) :
    S (node (s+l)) - S (node (t+h)) = X * K s t l h := by
  rw [S_node,S_node,K,mul_sub]

end StanleyM3.Connected

