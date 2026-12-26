module
public import StanleyM3.Three.InverseMinor
public import StanleyM3.Disjoint.Order

/-! Linear equations on three indexed entries at finite precision. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset

abbrev Trio (S : Type) := Fin 3 → S
variable {K : Type} [CommRing K]
variable {w f g : Trio K[X]} {P : K[X]}

def Against (n : ℕ) (w f : Trio K[X]) := X^n ∣ ∑ i, f i * w i

namespace Against

theorem short (he : Against n w f) (hi : i ≤ n) : Against i w f := mono_dvd he hi

theorem same (he : Against n w f) (hc : ∀ i, Close n (g i) (f i)) : Against n w g :=
  (Close.sum _ (fun i _ => (hc i).mul_right (w i))).dvd he

theorem plus (he : Against n w f) (hf : Against n w g) :
    Against n w (fun i => f i+g i) := by
  simp only [Against,add_mul,sum_add_distrib]
  exact dvd_add he hf

theorem minus (he : Against n w f) (hf : Against n w g) :
    Against n w (fun i => f i-g i) := by
  simp only [Against,sub_mul,sum_sub_distrib]
  exact dvd_sub he hf

theorem scale (he : Against n w f) (P : K[X]) : Against n w (fun i => P*f i) := by
  simp only [Against,mul_assoc,← mul_sum]
  exact dvd_mul_of_dvd_right he _

theorem unscale [IsDomain K] (hp : P.coeff 0 ≠ 0)
    (he : Against n w (fun i => P*f i)) : Against n w f := by
  simp only [Against,mul_assoc,← mul_sum] at he
  have hh : Close n (P*(∑ i, f i*w i)) (P*0) := by
    rw [Close,mul_zero,sub_zero];exact he
  simpa only [Against,Close,sub_zero] using hh.cancel hp

theorem remove (ht : t ≤ n) (he : Against n w (fun i => X^t*f i)) :
    Against (n-t) w f := by
  simp only [Against,mul_assoc,← mul_sum] at he
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hh := X_pow_dvd_iff.mp he (j+t) (by omega)
  rwa [coeff_X_pow_mul] at hh

theorem constant (he : Against n w (fun _ => 1)) (P : K[X]) :
    Against n w (fun _ => P) := by simpa only [mul_one] using he.scale P

theorem first (he : Against n w (fun _ => 1)) : X^n ∣ w 0 + w 1 + w 2 := by
  simpa only [Against,one_mul,Fin.sum_univ_three] using he

theorem three (he : Against n w f) : X^n ∣ f 0*w 0 + f 1*w 1 + f 2*w 2 := by
  simpa only [Against,Fin.sum_univ_three] using he

theorem determinant [IsDomain K] (hu : ∃ i, (w i).coeff 0 ≠ 0)
    (he : Against n w (fun _ => 1)) (hf : Against n w f) (hg : Against n w g) :
    X^n ∣ det (f 0) (f 1) (f 2) (g 0) (g 1) (g 2) := by
  let A := det (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
  have hx (i : Fin 3) : X^n ∣ w i*A := by
    obtain ⟨h₀,h₁,h₂⟩ := eliminate_all he.first hf.three hg.three
    fin_cases i
    · exact h₀
    · exact h₁
    exact h₂
  obtain ⟨i,hi⟩ := hu
  have he : Close n (w i*A) (w i*0) := by rw [Close,mul_zero,sub_zero];exact hx i
  simpa only [Close,sub_zero,A] using he.cancel hi

end Against
end StanleyM3.Three

