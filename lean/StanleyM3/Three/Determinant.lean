module
public import StanleyM3.Three.Parity

/-! Three linear comparisons with the common first row (1,1,1).
Keeping the determinant unnormalized avoids division in power series. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {S : Type} [CommRing S]
variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ J : S}

def det (X₁ X₂ X₃ Y₁ Y₂ Y₃ : S) :=
  (X₂-X₁)*(Y₃-Y₁) - (X₃-X₁)*(Y₂-Y₁)

theorem det_rotate (X₁ X₂ X₃ Y₁ Y₂ Y₃ : S) :
    det X₂ X₃ X₁ Y₂ Y₃ Y₁ = det X₁ X₂ X₃ Y₁ Y₂ Y₃ := by
  unfold det
  ring

theorem eliminate (h₀ : J ∣ Z₁+Z₂+Z₃) (hx : J ∣ X₁*Z₁+X₂*Z₂+X₃*Z₃)
    (hy : J ∣ Y₁*Z₁+Y₂*Z₂+Y₃*Z₃) :
    J ∣ Z₁ * det X₁ X₂ X₃ Y₁ Y₂ Y₃ := by
  have h₁ := dvd_sub hx (dvd_mul_of_dvd_right h₀ X₃)
  have h₂ := dvd_sub hy (dvd_mul_of_dvd_right h₀ Y₃)
  convert dvd_sub (dvd_mul_of_dvd_left h₁ (Y₂-Y₃)) (dvd_mul_of_dvd_left h₂ (X₂-X₃)) using 1
  unfold det
  ring

theorem add_rotate (x y z : S) : x + y + z = z + x + y := by abel

theorem eliminate_all (h₀ : J ∣ Z₁+Z₂+Z₃) (hx : J ∣ X₁*Z₁+X₂*Z₂+X₃*Z₃)
    (hy : J ∣ Y₁*Z₁+Y₂*Z₂+Y₃*Z₃) :
    J ∣ Z₁ * det X₁ X₂ X₃ Y₁ Y₂ Y₃ ∧
    J ∣ Z₂ * det X₁ X₂ X₃ Y₁ Y₂ Y₃ ∧ J ∣ Z₃ * det X₁ X₂ X₃ Y₁ Y₂ Y₃ := by
  refine ⟨eliminate h₀ hx hy,?_,?_⟩
  · rw [← det_rotate]
    exact eliminate (by rwa [add_rotate]) (by rwa [add_rotate]) (by rwa [add_rotate])
  rw [← det_rotate,← det_rotate]
  exact eliminate (by rwa [add_rotate,add_rotate]) (by rwa [add_rotate,add_rotate])
    (by rwa [add_rotate,add_rotate])

theorem vandermonde (A B F : S) :
    det (2*A) (2*B) (2*F) (A^2*2) (B^2*2) (F^2*2) =
      4*(B-A)*(F-A)*(F-B) := by
  unfold det
  ring

theorem det_zero (U V W P Q S : R[X]) :
    (det U V W P Q S).coeff 0 =
      det (U.coeff 0) (V.coeff 0) (W.coeff 0) (P.coeff 0) (Q.coeff 0) (S.coeff 0) := by
  simp only [det,coeff_zero_eq_eval_zero,eval_sub,eval_mul]

theorem cancel_three {U V W P Q S D E F : R[X]}
    (h₀ : X^n ∣ D+E+F) (hx : X^n ∣ U*D+V*E+W*F)
    (hy : X^n ∣ P*D+Q*E+S*F) (hu : (det U V W P Q S).coeff 0 ≠ 0) :
    X^n ∣ D ∧ X^n ∣ E ∧ X^n ∣ F := by
  obtain ⟨h₁,h₂,h₃⟩ := eliminate_all h₀ hx hy
  exact ⟨cancel_cost hu h₁,cancel_cost hu h₂,cancel_cost hu h₃⟩

end StanleyM3.Three

