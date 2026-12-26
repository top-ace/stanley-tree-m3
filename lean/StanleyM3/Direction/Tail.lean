module
public import StanleyM3.Direction.Residual

/-! Compare the residual interpolant with the original one after
removing its affine part.  Cancel the order of the second anchor
to obtain the bound for every coefficient of degree at least two. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Direction
open Finset Polynomial
open scoped Classical

open Interpolation

theorem coefficient_bound {F : Type*} [Field F] {m n r : ℕ} {p : Fin m}
    {x : Fin m → PowerSeries F} {P Q : (PowerSeries F)[X]} {a b : PowerSeries F}
    (hm : 2≤m) (hx : Function.Injective x)
    (hp : P.natDegree<m) (hq : Q.natDegree<m)
    (hh : ∃ z,IsUnit z ∧ x p=t F^r*z)
    (he : ∀ i,x p*(P.eval (x i)-a)-b*x i=t F^(r+n)*Q.eval (x i)) :
    ∀ j,2≤j → t F^n ∣ P.coeff j := by
  have heq : C (x p)*(P-C a)-C b*X=C (t F^(r+n))*Q := by
    have hdeg (H : (PowerSeries F)[X]) (hd : H.natDegree<m) :
        H.degree<↑(univ : Finset (Fin m)).card := by
      rw [card_univ,Fintype.card_fin]
      exact H.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd)
    apply eq_of_degrees_lt_of_eval_index_eq univ hx.injOn
    · apply hdeg
      refine (natDegree_sub_le ..).trans_lt (max_lt ?_ ?_)
      · exact (natDegree_C_mul_le ..).trans_lt
          ((natDegree_sub_le ..).trans_lt (max_lt hp (by rw [natDegree_C];omega)))
      exact (natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X];omega)
    · exact hdeg _ ((natDegree_C_mul_le ..).trans_lt hq)
    intro i _
    rw [eval_sub,eval_mul,eval_mul,eval_mul,eval_C,eval_C,eval_C,eval_X,eval_sub,eval_C]
    exact he i
  intro j hj
  obtain ⟨u,hu,hp'⟩ := hh
  have hh' := congrArg (fun H : (PowerSeries F)[X] => H.coeff j) heq
  have h₀ : (C a).coeff j=0 := coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C];omega)
  simp only [coeff_sub,coeff_C_mul,h₀,sub_zero,show (X : (PowerSeries F)[X]).coeff j=0 from
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X];omega),mul_zero] at hh'
  rw [hp',mul_assoc,pow_add,mul_assoc] at hh'
  exact hu.dvd_mul_left.mp (show t F^n ∣ u*P.coeff j from
    ⟨Q.coeff j,mul_left_cancel₀ (pow_ne_zero _ t_nonzero) hh'⟩)

open RTree M3 Interpolation
open Cross (Opening Controlled PairedMark heights top triangle)
open Pairing (Fr emb)
variable {a m s c k w H r g n : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j b p : Fin m}
variable {A B : R} {L U : Fin m → R}

variable (q : Opening a m s c k w H l h u v x y)
include q

theorem high_coefficients (hr : PairedMark a k r x y) {P : S[X]}
    (hP : P.natDegree<m) (hv : ∀ i,P.eval (nodesAt a k x b i)=mean r x y i) :
    ∀ j,2≤j → t Fr^(a+s+1-w) ∣ P.coeff j := by
  obtain ⟨p,hp,_⟩ := q.min_row b
  obtain ⟨Q,hQ,he⟩ := residual_fit q hr hp.symm
  have hh : ∃ z,IsUnit z ∧ nodesAt a k x b p = t Fr^(heights k x p b)*z := by
    rw [nodesAt,labels,← map_sub];exact image_start (q.top_contact hp.symm)
  apply coefficient_bound (a:=image (Cross.col r x b))
    (b:=image (Cross.col r x p)-image (Cross.col r x b))
    (by have := q.three;omega) (separate q b) hP hQ hh
  intro i
  rw [hv,mean_eq hr,← he,triangle,map_sub,map_mul,map_mul,map_sub,map_sub,map_sub,map_sub,
    nodesAt,labels,labels,mul_comm (image (top a k x p)-image (top a k x b))]

end StanleyM3.Direction
