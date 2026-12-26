module
public import StanleyM3.Shared.Lift

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable (K : Type) [Field K]

def sImage (x : RTree) := (Lz x).map ((castPoly K).comp geoZ)
def qImage (x : RTree) := (Dz x).map ((castPoly K).comp geoZ)

theorem qImage_eq (x : RTree) : qImage K x = C X + sImage K x := by
  rw [qImage,sImage,Dz_eq,Polynomial.map_add,Polynomial.map_C,RingHom.comp_apply,geo_Uz,add_comm]
  simp [castPoly]

theorem sImage_eq (x : RTree) : sImage K x = X * (x.children.map (qImage K)).prod := by
  rw [sImage,Lz,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_multiset_prod,Multiset.map_map]
  rfl

theorem qImage_monic (x : RTree) : (qImage K x).Monic := (Dz_monic x).map _
theorem qImage_degree (x : RTree) : (qImage K x).natDegree = x.order :=
  ((Dz_monic x).natDegree_map _).trans (Dz_degree x)

theorem qImage_zero (x : RTree) : (qImage K x).coeff 0 = X := by
  rw [qImage_eq,coeff_add,coeff_C_zero,sImage_eq,coeff_X_mul_zero,add_zero]

theorem qImage_mod (x : RTree) :
    (qImage K x).map (evalRingHom 0) = X^x.order := by
  induction x using RTree.induction with
  | h l ih =>
    rw [qImage_eq,sImage_eq,children_node,order_node,Polynomial.map_add,Polynomial.map_C,
      coe_evalRingHom,eval_X,map_zero,zero_add,Polynomial.map_mul,Polynomial.map_X,pow_succ']
    congr 1
    induction l using Multiset.induction_on with
    | empty => simp
    | cons x l hh =>
      rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,
        ih x (by simp),hh (fun y hy => ih y (by simp [hy])),total_cons,pow_add]

theorem qImage_irr (x : RTree) : Irreducible (qImage K x) := by
  have hd : (qImage K x).degree = (x.order : WithBot ℕ) := by
    rw [degree_eq_natDegree (qImage_monic K x).ne_zero,qImage_degree]
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (X_ne_zero : (X:K[X]) ≠ 0)).mpr prime_X)
  · rw [(qImage_monic K x).leadingCoeff,Ideal.mem_span_singleton]
    exact fun h => prime_X.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hd] at hn
    have hlt : n < x.order := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton,X_dvd_iff,coeff_zero_eq_eval_zero]
    change evalRingHom 0 _ = _
    rw [← coeff_map,qImage_mod,coeff_X_pow,ite_eq_right hlt.ne]
  · rw [hd];exact_mod_cast x.order_pos
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro h
    have he := h 1 (by decide)
    rw [qImage_zero,coeff_X_one] at he
    exact one_ne_zero he
  exact (qImage_monic K x).isPrimitive

theorem sImage_injective : Function.Injective (sImage K) := by
  intro x
  induction x using RTree.induction with
  | h s ih =>
    intro y h
    rw [sImage_eq,sImage_eq,children_node] at h
    have hp (t : Multiset RTree) : ∀ a ∈ t.map (qImage K), Prime a := by
      intro a ha
      obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp ha
      exact (qImage_irr K z).prime
    have hs := mul_left_cancel₀ X_ne_zero h
    have ht := Multiset.rel_map.mp (prime_factors_unique (hp s) (hp y.children)
      (by rw [hs];exact Associated.refl _))
    have he : s = y.children := Multiset.rel_eq.mp (ht.mono fun a ha b _ e =>
      ih a ha (by
        have eq := eq_of_monic_of_associated (qImage_monic K a) (qImage_monic K b) e
        rw [qImage_eq,qImage_eq] at eq
        exact add_left_cancel eq))
    rw [he,node_children]

theorem sImage_coeff (x : RTree) (i : ℕ) :
    (sImage K x).coeff i = castPoly K (geoZ ((Lz x).coeff i)) := coeff_map _ _

theorem geo_L (x : RTree) (i : ℕ) :
    castPoly ℚ (geoZ ((Lz x).coeff i)) = (Connected.S x).coeff i := by
  rw [geo_cast,← coeff_map,embed_L,Connected.S,coeff_map]

end StanleyM3.Shared
