module
public import StanleyM3.HFT.LowSquare
public import Mathlib.Algebra.CharZero.Infinite
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

theorem scalar_compare (hu : Transcendental K u)
    {c a b x y β γ : K} (hc : c ≠ 0) (hq : Quad u v c β γ)
    (he : algebraMap K E a + u * algebraMap K E b + v =
      algebraMap K E (-(c^2)⁻¹) * ((algebraMap K E x-u)*(algebraMap K E y-u))) :
    x+y = c^2 * (b+β) ∧ x*y = -(c^2) * (a+γ) := by
  have h := coefficients hu (a := -(c^2)⁻¹) (a' := -(c^2)⁻¹) (b := b+β)
    (b' := (c^2)⁻¹ * (x+y)) (c := a+γ) (c' := -(c^2)⁻¹*(x*y)) (by
      unfold Quad at hq
      simp only [map_mul,map_neg,map_inv₀,map_add] at *
      linear_combination he - hq)
  rw [h.2.1,h.2.2]
  constructor <;> field_simp

theorem compare_factors [CharZero K] (hu : Transcendental K u)
    {c β γ : K} {P Q A B : K[X]} (hq : Quad u v c β γ)
    (ht : Two (curve A B u v) u n c P Q) :
    P+Q = C (c^2) * (B+C β) ∧ P*Q = -C (c^2) * (A+C γ) := by
  have h (a : K) := congrArg (Polynomial.eval (algebraMap K E a)) ht.eq
  have hh (a : K) := scalar_compare hu ht.nz hq (a := A.eval a) (b := B.eval a)
    (x := P.eval a) (y := Q.eval a) (by
      simpa only [curve,edge,eval_add,eval_mul,eval_sub,eval_C,eval_map_apply] using h a)
  constructor
  · apply Polynomial.funext
    intro a
    simpa only [eval_add,eval_mul,eval_C] using (hh a).1
  · apply Polynomial.funext
    intro a
    simpa only [eval_add,eval_mul,eval_neg,eval_C] using (hh a).2

structure Form (n : ℕ) (c β γ : E) (A B P Q : E[X]) : Prop where
  nz : c ≠ 0
  pos : 0 < n
  dp : P.natDegree = n
  dq : Q.natDegree = n
  lp : P.leadingCoeff = c
  lq : Q.leadingCoeff = -c
  sum : P+Q = C (c^2) * (B+C β)
  prod : P*Q = -C (c^2) * (A+C γ)

theorem form_map [CharZero K] (hu : Transcendental K u)
    {c β γ : K} {P Q A B : K[X]} (hq : Quad u v c β γ)
    (ht : Two (curve A B u v) u n c P Q) :
    let φ := algebraMap K E
    Form n (φ c) (φ β) (φ γ) (A.map φ) (B.map φ) (P.map φ) (Q.map φ) := by
  intro φ
  obtain ⟨ha,hb⟩ := compare_factors hu hq ht
  refine ⟨(map_ne_zero_iff _ φ.injective).mpr ht.nz,ht.pos,by rw [natDegree_map,ht.dp],
    by rw [natDegree_map,ht.dq],by rw [leadingCoeff_map_of_injective φ.injective,ht.lp],
    by rw [leadingCoeff_map_of_injective φ.injective,ht.lq,map_neg],?_,?_⟩
  · rw [← Polynomial.map_add,ha,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_C,map_pow]
  · rw [← Polynomial.map_mul,hb,Polynomial.map_mul,Polynomial.map_neg,Polynomial.map_add,
      Polynomial.map_C,Polynomial.map_C,map_pow]

theorem Form.flip (h : Form n c β γ A B P Q) : Form n (-c) β γ A B Q P :=
  ⟨neg_ne_zero.mpr h.nz,h.pos,h.dq,h.dp,h.lq,by rw [neg_neg,h.lp],
    by rw [add_comm,neg_sq,h.sum],by rw [mul_comm,neg_sq,h.prod]⟩

theorem Form.gap {A' B' Q' : E[X]} (h : Form n c β γ A B P Q)
    (g : Form n c β γ A' B' P Q') :
    Q-Q' = C (c^2)*(B-B') ∧ A-A' = -(P*(B-B')) := by
  have hd : Q-Q' = C (c^2)*(B-B') := by linear_combination h.sum - g.sum
  refine ⟨hd,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 h.nz) : C (c^2) ≠ 0)
  linear_combination h.prod - g.prod - P*hd
end StanleyM3.HFT.Eliminate
