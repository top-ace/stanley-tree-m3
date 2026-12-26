module
public import StanleyM3.Triangle.Local

@[expose] public section
noncomputable section
namespace StanleyM3.Triangle
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint
open MvPolynomial (pderiv)
open scoped Classical
variable {a m s c k i j n r e g b z : ℕ} {l h u v T : Multiset RTree} {x y : RTree}

variable {S : Finset ℕ} {F : R}

def freeze (S : Finset ℕ) : R →ₐ[ℚ] R :=
  MvPolynomial.aeval fun i => if i∈S then 0 else p i

theorem freeze_p (i : ℕ) (S : Finset ℕ) :
    freeze S (p i)=if i∈S then 0 else p i := MvPolynomial.aeval_X .. 

theorem freeze_subst (hi : i∈S) (F : R) : freeze S (subst i 0 F)=freeze S F := by
  have he : (freeze S).comp (subst i 0)=freeze S := by
    apply MvPolynomial.algHom_ext
    intro j
    change freeze S (subst i 0 (p j))=freeze S (p j)
    by_cases h : j=i
    · subst j;rw [subst_at,map_zero,freeze_p,ite_eq_left hi]
    rw [subst_ne _ h]
  exact DFunLike.congr_fun he F

theorem freeze_low (hs : ∀ i∈S,r ≤ i) (hF : (wt F).natDegree<r) :
    freeze S F=F := by
  apply below_of_degree hF
  intro i hi
  rw [freeze_p,ite_eq_right (fun h => hi.not_ge (hs _ h))]

theorem freeze_layer (hs : ∀ i∈S,r ≤ i) (hi : i<r) (F : R) :
    layer (freeze S F) i=layer F i := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C c => simp [freeze]
  | add _ _ ih ih' => rw [map_add,Connected.layer_add,ih hi,ih' hi,Connected.layer_add]
  | mul_X F j ih =>
    rw [map_mul,layer_mul_p,freeze_p]
    split
    · rename_i hj
      rw [mul_zero,ite_eq_right (by have := hs j hj;omega)]
      simp [layer]
    rw [layer_mul_p,ih (by omega)]

theorem single_coeff (r : ℕ) (F : R) :
    (mark r F).coeff 1=subst r 0 (pderiv r F) := by
  rw [← mark_eval,mark_deriv,← coeff_zero_eq_eval_zero,coeff_derivative]
  simp

theorem second_coeff (r : ℕ) (F : R) :
    2 * (mark r F).coeff 2=subst r 0 (pderiv r (pderiv r F)) := by
  rw [← mark_eval,mark_deriv,mark_deriv,← coeff_zero_eq_eval_zero,coeff_derivative,coeff_derivative]
  norm_num
  ring


def simple (S : Finset ℕ) (r : ℕ) (x : RTree) :=
  geom (freeze S ((mark r x.Q).coeff 1))

def double (S : Finset ℕ) (r j : ℕ) (x : RTree) :=
  if r=j then geom (freeze S ((mark r x.Q).coeff 2))
  else geom (freeze S ((mark j ((mark r x.Q).coeff 1)).coeff 1))

theorem simple_eq (hs : ∀ i∈S,r ≤ i) (hr : r∈S) (hi : i<r) :
    (simple S r x).coeff i=(deriv r x).coeff i := by
  rw [simple,single_coeff,freeze_subst hr,deriv,geom_coeff,geom_coeff,freeze_layer hs hi]

theorem double_eq (hs : ∀ i∈S,r ≤ i) (hr : r∈S) (hj : j∈S)
    (hx : x.order=a) (ha : a<3*r) :
    double S r j x=ordinaryD r j x := by
  have hf : freeze S (pderiv j (pderiv r x.Q))=pderiv j (pderiv r x.Q) :=
    freeze_low hs ((pd_bound (pd_bound ((bounds x).1.trans_eq hx) r) j).trans_lt
      (by have := hs _ hj;omega))
  unfold double
  split
  · rename_i he
    subst j
    apply mul_left_cancel₀ (two_ne_zero (α:=Series))
    rw [ordinary_repeat,← map_ofNat geom 2,← map_mul,← map_ofNat (freeze S) 2,
      ← map_mul,second_coeff,freeze_subst hr,hf]
    rfl
  rename_i h
  rw [ordinary_distinct h,single_coeff,single_coeff,freeze_subst hj,subst_deriv (Ne.symm h),
    freeze_subst hr,hf]
  rfl

end StanleyM3.Triangle
