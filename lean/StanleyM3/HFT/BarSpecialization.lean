module
public import StanleyM3.HFT.Main

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.IntegralTree
open RTree Polynomial
variable {x y z : RTree} {f : R} {r i : ℕ}
variable (K : Type) [Field K]
open Unused

def rho : Z →+* K[X] := MvPolynomial.eval₂Hom (Int.castRingHom _) fun _ => X
def imageD (x : RTree) := (Dz x).map (rho K)
def imageL (x : RTree) := (Lz x).map (rho K)

theorem imageD_monic (x : RTree) : (imageD K x).Monic := (Dz_monic x).map _
theorem imageD_degree (x : RTree) : (imageD K x).natDegree = x.order :=
  ((Dz_monic x).natDegree_map _).trans (Dz_degree x)

theorem imageD_eq (x : RTree) :
    imageD K x = imageL K x + C (rho K (Uz x)) := by
  rw [imageD,Dz_eq,Polynomial.map_add,Polynomial.map_C]; rfl

theorem imageL_eq (x : RTree) :
    imageL K x = X*(x.children.map (imageD K)).prod := by
  rw [imageL,Lz,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_multiset_prod,Multiset.map_map]
  rfl

theorem Lz_zero (x : RTree) : (Lz x).coeff 0 = 0 := by simp [Lz]

theorem imageU_eq (x : RTree) : rho K (Uz x) = X * (imageL K x).eval 1 := by
  rw [Uz,map_sum,imageL,eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le),
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),coeff_map,Lz_zero,map_zero,zero_mul,zero_add,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,coeff_map,one_pow,mul_one]
  simp [rho]

theorem image_lead (x : RTree) :
    (imageL K x).map (evalRingHom 0) = X ^ x.order ∧
    (imageD K x).map (evalRingHom 0) = X ^ x.order := by
  induction x using RTree.induction with
  | h s ih =>
    have h : (imageL K (node s)).map (evalRingHom 0) = X^(node s).order := by
      rw [imageL_eq,children_node,Polynomial.map_mul,Polynomial.map_X,order_node,pow_succ']
      congr 1
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s h =>
        rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,total_cons,pow_add,
          (ih x (Multiset.mem_cons_self ..)).2,h (fun z hz => ih z (Multiset.mem_cons_of_mem hz))]
    exact ⟨h,by rw [imageD_eq,imageU_eq,Polynomial.map_add,Polynomial.map_C,h]; simp⟩

theorem imageU_linear (x : RTree) : (rho K (Uz x)).coeff 1 = 1 := by
  rw [imageU_eq,coeff_X_mul,coeff_zero_eq_eval_zero]
  have he := congrArg (eval (1:K)) (image_lead K x).1
  rw [← map_one (evalRingHom (0:K)),eval_map_apply] at he
  simpa using he


theorem imageD_irreducible (x : RTree) : Irreducible (imageD K x) := by
  have hd : (imageD K x).degree = (x.order : WithBot ℕ) := by
    rw [degree_eq_natDegree (imageD_monic K x).ne_zero,imageD_degree]
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (X_ne_zero : (X : K[X]) ≠ 0)).mpr prime_X)
  · rw [(imageD_monic K x).leadingCoeff,Ideal.mem_span_singleton]
    exact fun h => prime_X.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hd] at hn
    have hlt : n < x.order := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton,X_dvd_iff,coeff_zero_eq_eval_zero]
    change evalRingHom 0 _ = _
    rw [← coeff_map,(image_lead K x).2,coeff_X_pow,ite_eq_right hlt.ne]
  · rw [hd]; exact_mod_cast x.order_pos
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro h
    have he := h 1 (by decide)
    rw [imageD_eq,coeff_add,imageL,coeff_map,Lz_zero,map_zero,zero_add,coeff_C_zero,
      imageU_linear] at he
    exact one_ne_zero he
  · exact (imageD_monic K x).isPrimitive

theorem imageD_injective : Function.Injective (imageD K) := by
  intro x
  induction x using RTree.induction with
  | h s ih =>
    intro y h
    have hU := congrArg (fun a : K[X][X] => a.coeff 0) h
    simp only [imageD_eq,coeff_add,imageL,coeff_map,Lz_zero,map_zero,zero_add,coeff_C_zero] at hU
    rw [imageD_eq,imageD_eq,hU,imageL_eq,imageL_eq,children_node] at h
    have hp (t : Multiset RTree) : ∀ a ∈ t.map (imageD K), Prime a := by
      intro a ha
      obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp ha
      exact (imageD_irreducible K z).prime
    have hs := mul_left_cancel₀ X_ne_zero (add_right_cancel h)
    have ht := Multiset.rel_map.mp (prime_factors_unique (hp s) (hp y.children)
      (by rw [hs]; exact Associated.refl _))
    have he : s = y.children := Multiset.rel_eq.mp (ht.mono fun a ha b _ e =>
      ih a ha (eq_of_monic_of_associated (imageD_monic K a) (imageD_monic K b) e))
    rw [he,node_children]

theorem separated_pieces (ho : x.order = y.order)
    (h : ∀ i < x.order, rho K (piece x i) = rho K (piece y i)) : x = y := by
  have he : imageL K x = imageL K y := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [imageL,imageL,coeff_map,coeff_map]
    by_cases h0 : i = 0
    · rw [h0,Lz_zero,Lz_zero]
    by_cases hi : i ≤ x.order
    · have hh := h (x.order-i) (by omega)
      rwa [piece,piece,← ho,Nat.sub_sub_self hi] at hh
    rw [coeff_eq_zero_of_natDegree_lt (by rw [Lz_degree]; omega : (Lz x).natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by rw [Lz_degree]; omega : (Lz y).natDegree < i)]
  apply imageD_injective K
  rw [imageD_eq,imageD_eq,imageU_eq,imageU_eq,he]

end StanleyM3.HFT.IntegralTree
