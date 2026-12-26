module
public import StanleyM3.Many.Elementary

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}

theorem raw_test (hh : ∀ i,Van i (σ i)) (hf : Agree n F 0) :
    Van n (assess σ F) := by
  choose f he using (fun i => (hh i).dvd)
  let φ := eval₂RingHom (assess f) X
  have h₀ : φ X = X := eval₂_X ..
  have h₁ (p : R) : φ (C p)=assess f p := eval₂_C ..
  have hv : assess σ F = φ (wt F) := by
    clear hf
    induction F using MvPolynomial.induction_on with
    | C a =>
      rw [show wt (MvPolynomial.C a)=C (MvPolynomial.C a) by
        simp [wt,algebraMap_apply,MvPolynomial.algebraMap_eq],h₁]
      simp [assess]
    | add F G hF hG => rw [map_add,map_add,map_add,hF,hG]
    | mul_X F i hF =>
      rw [map_mul,map_mul,map_mul,hF,← show p i = MvPolynomial.X i from rfl,
        assess_p,he,wt_p,map_mul,h₁,assess_p,map_pow,h₀,mul_comm (f i)]
  have hd : X^n ∣ wt F := X_pow_dvd_iff.mpr fun i hi => layers_agree hf hi
  have ht := map_dvd φ hd
  rw [map_pow,h₀,← hv] at ht
  exact ht

variable (q : Chart a m s r b l h v x y)
include q

theorem Chart.low : Agree ((m-1)*a+s+1) (core l h) 0 :=
  agree_sub.mpr (q.cancel rfl).2

theorem Chart.paid (τ : ℕ → ℚ) (z w : T) :
    Van ((m-1)*a+s+1) (fullAt τ r b x y 0 (X^r*z) (X^r*w)) := by
  rw [fullAt,← q.eval]
  apply raw_test _ q.low
  intro i
  rw [perturb]
  apply Van.add (show Van i (base τ i) from dvd_mul_left _ _)
  split
  · exact Van.zero _
  split
  · subst i; exact dvd_mul_right _ _
  split
  · subst i; exact (pow_dvd_pow X q.small.le).trans (dvd_mul_right _ _)
  exact Van.zero _

theorem Chart.change (τ : ℕ → ℚ) (z w : T) (h : Van n w) :
    Van ((m-1)*a+s+1+n) (fullAt τ r b x y 0 (X^r*z) (X^r*w) -
      fullAt τ r b x y 0 (X^r*z) 0) := by
  let G (x' : Fin m → RTree) := ∏ i, (C (Arow τ x' i+X^r*z*Erow τ r x i)+
    X*C (X^r*Erow τ b x' i))
  have he (W : T) : (G x-G y).eval W=fullAt τ r b x y 0 (X^r*z) (X^r*W) := by
    simp only [G,fullAt,spread,pencil,eval_sub,eval_prod,eval_add,eval_C,eval_mul,eval_X,zero_add]
    congr 1 <;> exact prod_congr rfl (fun _ _ => by ring)
  have hv := lipschitz (F:=G x-G y) (n:=(m-1)*a+s+1) (fun W => by
    rw [he]; exact q.paid ..) (show Van n (w-0) by rwa [sub_zero])
  rwa [he,he,mul_zero] at hv

end StanleyM3.Many
