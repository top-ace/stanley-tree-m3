module
public import StanleyM3.HFT.Missing
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
@[expose] public section
open Polynomial
noncomputable section
namespace StanleyM3.HFT.High
open RTree Unused
variable {x y : RTree}

def barred (x : RTree) := x.D.map barR
def stripped (x : RTree) := x.L.map barR

theorem barred_monic (x : RTree) : (barred x).Monic := x.D_monic.map _
theorem barred_deg (x : RTree) : (barred x).natDegree = x.order :=
  (x.D_monic.natDegree_map _).trans x.D_degree

theorem barred_irr (x : RTree) : Irreducible (barred x) := by
  have hd : (barred x).degree = (x.order : WithBot ℕ) := by
    rw [degree_eq_natDegree (barred_monic x).ne_zero,barred_deg]
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (X_ne_zero : (X : ℚ[X]) ≠ 0)).mpr prime_X)
  · rw [(barred_monic x).leadingCoeff,Ideal.mem_span_singleton]
    exact fun h => prime_X.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hd] at hn
    have hlt : n < x.order := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton,X_dvd_iff,barred,coeff_map,bar_zero,← coeff_map aug,
      aug_D,coeff_X_pow,ite_eq_right hlt.ne]
  · rw [hd]; exact_mod_cast x.order_pos
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro h
    have he := h 1 (by decide)
    rw [barred,coeff_map,D_eq,coeff_add,core_zero,coeff_C_zero,zero_add,linear_U] at he
    exact one_ne_zero he
  · exact (barred_monic x).isPrimitive

theorem barred_eq (x : RTree) : barred x = stripped x + C (barR x.U) := by
  rw [barred,D_eq,Polynomial.map_add,Polynomial.map_C]; rfl

theorem stripped_eq (x : RTree) : stripped x = X * (x.children.map barred).prod := by
  rw [stripped,L_eq,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_multiset_prod,Multiset.map_map]
  rfl

theorem barred_injective : Function.Injective barred := by
  intro x
  induction x using RTree.induction with
  | h s ih =>
    intro y h
    have hU := congrArg (fun a : ℚ[X][X] => a.coeff 0) h
    simp only [barred,coeff_map,D_eq,coeff_add,core_zero,coeff_C_zero,zero_add] at hU
    rw [barred_eq,barred_eq,hU,stripped_eq,stripped_eq,children_node] at h
    have hp (t : Multiset RTree) : ∀ a ∈ t.map barred, Prime a := by
      intro a ha
      obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp ha
      exact (barred_irr z).prime
    have hs := mul_left_cancel₀ X_ne_zero (add_right_cancel h)
    have ht := Multiset.rel_map.mp (prime_factors_unique (hp s) (hp y.children)
      (by rw [hs]; exact Associated.refl _))
    have he : s = y.children := Multiset.rel_eq.mp (ht.mono fun a ha b _ e =>
      ih a ha (eq_of_monic_of_associated (barred_monic a) (barred_monic b) e))
    rw [he,node_children]

theorem bar_completion (x : RTree) : barR x.U = X * (stripped x).eval 1 := by
  rw [completion_sum x le_rfl,map_sum]
  have he : (stripped x).eval 1 =
      ∑ i ∈ Finset.Ico 1 (x.order+1), barR (x.L.coeff i) := by
    rw [stripped,eval_eq_sum_range, x.L_monic.natDegree_map,L_degree,
      show Finset.range (x.order+1) = Finset.Ico 0 (x.order+1) by ext; simp,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < x.order+1)]
    simp [coeff_map,core_zero]
  rw [he,Finset.mul_sum]
  simp [bar_p]

theorem barred_values (x : RTree) :
    (barred x).eval 1 = (1+X)^x.order ∧
    (stripped x).eval 1 = (1+X)^(x.order-1) := by
  induction x using RTree.induction with
  | h s ih =>
    have h : (stripped (node s)).eval 1 = (1+X)^total s := by
      rw [stripped_eq,children_node,eval_mul,eval_X,one_mul]
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons a s hs =>
        rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,(ih a (by simp)).1,
          hs (fun z hz => ih z (Multiset.mem_cons_of_mem hz)),total_cons,pow_add]
    rw [barred_eq,eval_add,eval_C,bar_completion,h,order_node,pow_succ',Nat.add_sub_cancel]
    exact ⟨by ring,rfl⟩

theorem same_bar_U (h : x.order = y.order) : barR x.U = barR y.U := by
  rw [bar_completion,bar_completion,(barred_values _).2,(barred_values _).2,h]

end StanleyM3.HFT.High
