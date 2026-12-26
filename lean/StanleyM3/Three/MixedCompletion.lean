module
public import StanleyM3.Three.CubicDerivative

/-! Completion after two repeated marks and one further mark.
The identity allows all three indices to coincide. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_comm)
variable {w : ℕ}

def slice (w : ℕ) (F : R) := (geom F).coeff w

theorem completion_geo (hz : complete n F = 0)
    (hb : 0 < b) (hc : 0 < c) (hi : 0 < i)
    (hn : n = m*b+t*c+i+w) (hl : X^w ∣ geom (pderiv i (M3.mix b c m t F))) :
    (m:ℚ[X])*slice w (pderiv i (M3.mix b c (m-1) t F)) +
      (t:ℚ[X])*slice w (pderiv i (M3.mix b c m (t-1) F)) +
      slice w (M3.mix b c m t F) = 0 := by
  have he := congrArg (pderiv i) (mix_complete F hb hc (show n = m*b+t*c+(i+w) by omega))
  rw [hz,show M3.mix b c m t 0 = 0 by simp [M3.mix],map_zero,map_add,map_add,map_nsmul,map_nsmul,
    Connected.pderiv_layer,Connected.pderiv_layer,ite_eq_left (by omega),ite_eq_left (by omega),
    Connected.pderiv_complete _ hi (by omega),show i+w-i=w by omega] at he
  have h := congrArg (fun z => (geom z).coeff w) he
  rw [map_zero,coeff_zero,map_add,map_add,map_add,early_complete hl,add_zero,
    map_nsmul,map_nsmul,geom_layer,geom_layer,geom_layer,coeff_add,coeff_add,
    nsmul_eq_mul,nsmul_eq_mul,coeff_natCast_mul,coeff_natCast_mul,
    coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow,ite_eq_left rfl,
    ite_eq_left rfl,ite_eq_left rfl,eq_comm] at h
  exact h

theorem completion_two (hz : complete n F = 0)
    (hb : 0 < b) (hi : 0 < i) (hj : 0 < j)
    (hn : n = m*b+i+j+w) (hl : X^w ∣ geom (pderiv j (pderiv i (pd b m F)))) :
    (m:ℚ[X])*slice w (pderiv j (pderiv i (pd b (m-1) F))) +
      slice w (pderiv j (pd b m F)) + slice w (pderiv i (pd b m F)) = 0 := by
  have he := completion_geo (t := 1) hz hb hi hj (by omega : n = m*b+1*i+j+w)
    (by rw [M3.mix,pd_succ,pd_zero];exact hl)
  simpa only [M3.mix,pd_succ,pd_zero,Nat.sub_self,Nat.cast_one,one_mul] using he

theorem raw_vanish (hh : Agree n F 0)
    (hn : m*b+i+w < n) : slice w (pderiv i (pd b m F)) = 0 := by
  have hd := ((hh.iter b m).pd i)
  rw [pd_zero_poly,map_zero] at hd
  rw [slice,geom_coeff,layers_agree hd (by omega),map_zero]

end StanleyM3.Three

