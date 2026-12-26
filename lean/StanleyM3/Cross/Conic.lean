module
public import StanleyM3.Cross.Square
public import StanleyM3.Moments.PolygonSize
public import StanleyM3.Moments.PolygonOrbit

/-! The first three constant-layer moments recover the barycentric
weights and a quadratic for their squares. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open Moments (alpha Quadratic)
variable {K : Type} [Field K] {m d : ℕ}
  {b L U D : Fin m → K} {c : K}

theorem barycentric (hb : Function.Injective b) (hd : ∀ i, D i ≠ 0)
    (hs : 0 < m) (hm : ∀ j, j+1<m → ∑ i,D i*b i^j=0) :
    ∃ c : K, c ≠ 0 ∧ ∀ i,D i=c*alpha b i := by
  obtain ⟨P,hP,hv⟩ := (Moments.low_moments_iff (d:=0) hb D).mp
    (fun j hj => hm j (by omega))
  have he (i) : D i=P.coeff 0*alpha b i := by
    rw [hv i,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP),eval_C,coeff_C_zero,mul_comm]
  exact ⟨P.coeff 0, left_ne_zero_of_mul ((he ⟨0,hs⟩).symm.trans_ne (hd _)),he⟩

theorem fit (hb : Function.Injective b) (hc : c ≠ 0) (hd : ∀ i,D i=c*alpha b i)
    (hm : ∀ j, j+d+1<m → ∑ i,D i*L i*b i^j=0) :
    ∃ P : K[X], P.natDegree ≤ d ∧ ∀ i, P.eval (b i) = L i := by
  apply Moments.poly_of_low_moments hb
  intro j hj
  apply mul_left_cancel₀ hc
  rw [mul_zero,mul_sum]
  exact Eq.trans (sum_congr rfl fun i _ => by rw [hd];ring) (hm j hj)

theorem conic (hs : 3 ≤ m) (hb : Function.Injective b) (hc : c ≠ 0)
    (hd : ∀ i,L i-U i=c*alpha b i)
    (h₂ : ∀ j, j+2<m → ∑ i,(L i^2-U i^2)*b i^j=0)
    (h₃ : ∀ j, j+3<m → ∑ i,(L i^3-U i^3)*b i^j=0) :
    ∃ Q, Quadratic b Q := by
  obtain ⟨P,hP,hp⟩ := fit (D:=fun i => L i-U i) (d:=1) (L:=fun i => L i+U i)
    hb hc hd (fun j hj => Eq.trans (sum_congr rfl fun i _ => by ring) (h₂ j (by omega)))
  obtain ⟨F,hF,hf⟩ := fit (D:=fun i => L i-U i) (d:=2)
    (L:=fun i => L i^2+L i*U i+U i^2)
    hb hc hd (fun j hj => Eq.trans (sum_congr rfl fun i _ => by ring) (h₃ j (by omega)))
  refine ⟨C ((c^2)⁻¹)*(C 4*F-C 3*P^2),hs,hb,?_,?_⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    apply (natDegree_sub_le ..).trans
    refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
    · rw [natDegree_C,zero_add];exact hF
    rw [natDegree_C,zero_add,natDegree_pow];omega
  intro i
  rw [eval_mul,eval_C,eval_sub,eval_mul,eval_mul,eval_C,eval_C,eval_pow,hp,hf,
    show 4*(L i^2+L i*U i+U i^2)-3*(L i+U i)^2=(L i-U i)^2 by ring,
    hd,mul_pow,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hc),one_mul]

end StanleyM3.Cross
