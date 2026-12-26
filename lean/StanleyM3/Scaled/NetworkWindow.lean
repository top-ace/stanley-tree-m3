module
public import StanleyM3.Scaled.Comparison
public import StanleyM3.SixDetails.NetPolynomial

/-! The genuine-root hypothesis holds for the rational polynomial
networks of the immediate mismatch. Extend it to power series by
sampling both arguments. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Scaled
open Polynomial Finset Interpolation
open Many (T Network Van Tests moments edge delta)
open scoped Classical
variable {m k d e u c n w W : ℕ} {A A' E B B' Z J M : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {b i j : Fin m}


def embed : T →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
def rows (A : Fin m → T) (j : Fin m) := embed (A j)

theorem embed_X : embed X=t ℚ := Polynomial.coe_X
theorem embed_C (a : ℚ) : embed (C a)=PowerSeries.C a := Polynomial.coe_C _
theorem embed_coeff (P : T) (i : ℕ) : PowerSeries.coeff i (embed P)=P.coeff i :=
  Polynomial.coeff_coe ..

theorem embed_low (P : T) (n : ℕ) : t ℚ^n ∣ embed P ↔ Van n P := by
  simp only [t,PowerSeries.X_pow_dvd_iff,embed_coeff,Van,X_pow_dvd_iff]

theorem large_eval {P : (PowerSeries ℚ)[X]} (h : ∀ a : ℚ,t ℚ^n ∣ P.eval (PowerSeries.C a))
    (p : PowerSeries ℚ) : t ℚ^n ∣ P.eval p := by
  obtain ⟨Q,hQ⟩ := sample h
  rw [hQ,eval_mul,eval_C]
  exact dvd_mul_right _ _

theorem extend_window {v y z : Fin m → PowerSeries ℚ}
    (h : ∀ p q : ℚ,t ℚ^n ∣ gap v y z (PowerSeries.C p) (t ℚ^c*PowerSeries.C q))
    (p q : PowerSeries ℚ) : t ℚ^n ∣ gap v y z p (t ℚ^c*q) := by
  let P (a : Fin m → PowerSeries ℚ) (r : PowerSeries ℚ) :=
    ∏ j,(X+C (a j+t ℚ^c*r*v j))
  have hp (r s) : gap v y z s (t ℚ^c*r)=(P y r-P z r).eval s := by
    simp only [P,eval_sub,eval_prod,eval_add,eval_X,eval_C,gap,form,add_assoc]
  let Q (a : Fin m → PowerSeries ℚ) := ∏ j,(C (p+a j)+X*C (t ℚ^c*v j))
  have hq (r) : gap v y z p (t ℚ^c*r)=(Q y-Q z).eval r := by
    simp only [Q,eval_sub,eval_prod,eval_add,eval_X,eval_mul,eval_C,gap,form]
    congr 1 <;> exact prod_congr rfl fun _ _ => by ring
  rw [hq]
  refine large_eval (fun r => ?_) q
  rw [← hq,hp]
  exact large_eval (fun s => by rw [← hp];exact h s r) p

variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem network_window (b : Fin m) (hc : c≤k) (n : ℕ) :
    Window (rows E) (rows A) (rows A') b c n := by
  intro hr
  have hl (z : T) : Van n (Many.atLine A A' E B B' b (X^c*z) 0) := by
    rw [← embed_low]
    simpa only [Many.atLine,zero_mul,add_zero,map_prod,map_add,map_sub,map_mul,map_pow,
      embed_X,rows] using hr (embed z)
  apply extend_window
  intro i j
  have hv := (embed_low _ _).mpr (q.firstColumn b c n hc hl (C i) (C j))
  simpa only [Many.spread,Many.pencil,zero_mul,add_zero,map_prod,map_add,map_sub,
    map_mul,map_pow,embed_X,embed_C,rows,gap,form] using hv

end StanleyM3.Scaled
