module
public import StanleyM3.Cross.Beyond

/-! Detect inverse collinearity after clearing the three unit denominators. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

def reverseP (j : ℕ) (z : RTree) := ∑ i ∈ range j,(1-z.P)^i

theorem reverse_cancel (j : ℕ) (z : RTree) : Agree j (z.P * reverseP j z) 1 := by
  have hv : Agree 1 (1-z.P) 0 := by
    rw [agree_sub]
    intro i hi
    rw [show i=0 by omega,P_zero]
    simp [layer]
  have hs := hv.pow_zero j
  rw [mul_one] at hs
  have h₁ : z.P * reverseP j z = 1-(1-z.P)^j := by
    have h₀ := geom_sum_mul_neg (1-z.P) j
    rw [sub_sub_cancel,mul_comm] at h₀
    exact h₀
  rw [h₁]
  simpa only [sub_zero] using (Agree.refl _ (1:R)).sub hs

theorem reverse_profile (z : RTree) (hn : n < j) : profile true z n = layer (reverseP j z) n := by
  have he := quotient_congr (reverse_cancel j z) z.P hn
  rw [quotient_mul _ (P_zero _),quotient_series,map_one,Polynomial.coe_one,one_mul] at he
  rw [profile,HFT.Profiles.embed_entries]
  exact he.symm

theorem inv_clear (j : ℕ) (x y z : RTree) :
    Agree j ((reverseP j x - reverseP j y)*(x.P*y.P*z.P)) ((y.P-x.P)*z.P) := by
  have hv := ((reverse_cancel j x).mul (Agree.refl j (y.P*z.P))).sub
    ((reverse_cancel j y).mul (Agree.refl j (x.P*z.P)))
  convert hv using 1 <;> ring

theorem inverse_clash {x y z : RTree} (hx : x.order=d) (hy : y.order=d)
    (hz : z.order=d) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (ha : A≠0) (hA : Pure H A) (hB : Pure H B)
    (he : Agree (H+d) ((x.P-y.P)*z.P*A) ((x.P-z.P)*y.P*B)) : False := by
  let U := x.P*y.P*z.P
  have hU : Starts 0 U := starts_zero.mpr (by
    rw [show U = _ from rfl,Pairing.layer_mul_zero_index,Pairing.layer_mul_zero_index,
      P_zero,P_zero,P_zero,one_mul,one_mul];exact one_ne_zero)
  have h₁ : Agree d ((reverseP d x-reverseP d y)*U) (-(x.P-y.P)*z.P) := by
    rw [neg_sub];exact inv_clear d x y z
  have h₂ : Agree d ((reverseP d x-reverseP d z)*U) (-(x.P-z.P)*y.P) := by
    rw [neg_sub,show U=x.P*z.P*y.P by unfold U;ring]
    exact inv_clear d x z y
  have h₃ := aff_power h₁ hA
  have h₄ := aff_power h₂ hB
  rw [mul_right_comm _ U,neg_mul,neg_mul] at h₃ h₄
  have h₅ : Agree (H+d) (-((x.P-y.P)*z.P*A)) (-((x.P-z.P)*y.P*B)) := by
    simpa using (Agree.refl _ (0:R)).sub he
  have hv := (h₃.trans (h₅.trans h₄.symm)).cancel hU
  apply profile_clash true hx hy hz hxy hxz hyz ha (B:=B)
  intro n hn
  have h₀ := hv (n+H) (by omega)
  rw [split_pure hA,split_pure hB,ite_eq_left (Nat.le_add_left _ _),
    ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,layer_sub,layer_sub] at h₀
  rw [reverse_profile _ hn,reverse_profile _ hn,reverse_profile _ hn]
  exact h₀

end StanleyM3.Cross
