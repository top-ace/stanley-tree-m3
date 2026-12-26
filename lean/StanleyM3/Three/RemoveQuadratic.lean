module
public import StanleyM3.Three.ThreeContacts

/-! Elimination of a paired quadratic from the second moments.
The determinant argument uses only multiplication and cancellation. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}


open Finset
variable {w : ℕ} {K : Type} [CommRing K] [IsDomain K] {U V W : K[X]}
variable {f g y d' : Trio K[X]}

theorem peel_factor (h₀ : X^j ∣ U) (hn : U.coeff j ≠ 0) (he : X^(j+n) ∣ U*V) :
    X^n ∣ V := by
  obtain ⟨T,rfl⟩ := h₀
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at hn
  rw [pow_add,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at he
  have hc : Close n (T*V) (T*0) := by rw [Close,mul_zero,sub_zero];exact he
  simpa only [Close,sub_zero] using hc.cancel hn

theorem change_factor (h₀ : X^j ∣ U) (hn : U.coeff j ≠ 0) (he : X^n ∣ U*V)
    (hv : X^j ∣ W) : X^n ∣ W*V := by
  rcases le_or_gt n j with h|h
  · exact dvd_mul_of_dvd_left (mono_dvd hv h) _
  have hf := peel_factor (n := n-j) h₀ hn (by rwa [Nat.add_sub_of_le h.le])
  convert mul_dvd_mul hv hf using 1
  rw [← pow_add,Nat.add_sub_of_le h.le]

omit [IsDomain K] in
theorem Against.alternate (hf : Against (w+1) f y) (hg : Against (w+1) g y)
    (hF : X^n ∣ f 0) (hG : X^n ∣ g 0) :
    Against (n+(w+1)) (fun i => f 0*g i-g 0*f i) y := by
  simp only [Against,mul_sub,mul_left_comm _ (f 0),mul_left_comm _ (g 0),
    sum_sub_distrib,← mul_sum]
  rw [pow_add]
  exact dvd_sub (mul_dvd_mul hF hg) (mul_dvd_mul hG hf)

theorem eliminate_paired (hF : X^n ∣ f 0) (hF' : (f 0).coeff n ≠ 0)
    (hG : X^(n+1) ∣ g 0) (hf : Against (w+1) f (fun _ => 1))
    (hg : Against (w+1) g (fun _ => 1)) (hf' : Against (w+1) f y) (hg' : Against (w+1) g y)
    (hd : Against w f d') (hL : X^j ∣ y 1-y 2) (hL' : (y 1-y 2).coeff j ≠ 0)
    (hu : X^j ∣ d' 1-d' 2) : Against (w+1) g d' := by
  have hh := (hf.alternate hg hF (mono_dvd hG (by omega))).first
  have hh' := (hf'.alternate hg' hF (mono_dvd hG (by omega))).three
  have he : X^(n+(w+1)) ∣ (y 1-y 2)*(f 0*g 1-g 0*f 1) := by
    convert dvd_sub hh' (dvd_mul_of_dvd_right hh (y 2)) using 1
    ring
  have hv := change_factor hL hL' he hu
  have hw : X^(n+(w+1)) ∣ g 0 * (d' 0*f 0+d' 1*f 1+d' 2*f 2) := by
    rw [show n+(w+1) = n+1+w by omega,pow_add]
    exact mul_dvd_mul hG hd.three
  rw [Against,Fin.sum_univ_three]
  apply peel_factor hF hF'
  convert dvd_add (dvd_add hv (dvd_mul_of_dvd_right hh (d' 2))) hw using 1
  ring

end StanleyM3.Three

