module
public import StanleyM3.HFT.LowerCyclotomic
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

theorem leading (hw : Place.Base K w) (hs : 1 < w s) (P : K[X]) :
    w (aeval s P - algebraMap K E P.leadingCoeff * s^P.natDegree) < w s^P.natDegree := by
  have he := congrArg (aeval s) P.eraseLead_add_C_mul_X_pow
  rw [map_add,map_mul,aeval_C,map_pow,aeval_X] at he
  rw [← eq_sub_of_add_eq he]
  by_cases h₀ : P.eraseLead = 0
  · rw [h₀,map_zero,map_zero]; exact pow_pos (zero_lt_one.trans hs) _
  rw [hw.large hs h₀]
  exact pow_lt_pow_right₀ hs (P.lt_natDegree_of_mem_eraseLead_support
    (natDegree_mem_support_of_ne_zero h₀))

theorem power_unit (hr : 0 < r) (hz : z^r = 1) (w : Valuation E Γ) : w z = 1 := by
  apply (pow_left_inj₀ zero_le zero_le hr.ne').mp
  rw [← map_pow,hz,map_one,one_pow]

theorem smaller_power (hs : 1 < w s) (hu : w u < w s ^ j)
    (he : w t = w s) (hb : w a ≤ w t ^ d) :
    w (u*a) < w s^(j+d) := by
  rw [map_mul,pow_add]
  rw [he] at hb
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb zero_le)
    (mul_lt_mul_of_pos_right hu (pow_pos (zero_lt_one.trans hs) _))

theorem root_size_le (hw : Place.Base K w) (h : Shape A B j d)
    (hs : 1 < w s) (hu : w u < w s ^ j) (hf : (curve A B u v).IsRoot s)
    (ht : (curve A B u v).IsRoot t) : w t ≤ w s := by
  by_contra! he
  have hv := h.growth hw hf hs hu
  have hv' := h.growth hw ht (hs.trans he) (hu.trans_le (pow_le_pow_left₀ zero_le he.le j))
  exact (pow_lt_pow_iff_left₀ zero_le zero_le (Nat.add_pos_left h.hj d).ne' |>.mpr he).ne
    (hv.symm.trans hv')

theorem approximate (hw : Place.Base K w) (h : Shape A B j d)
    (hs : 1 < w s) (hu : w u < w s ^ j) (he : w t = w s) :
    w ((aeval t A + u * aeval t B) - t^(j+d)) < w s^(j+d) := by
  have ht : 1 < w t := he.symm ▸ hs
  have ha := leading hw ht A
  rw [h.ma.leadingCoeff,h.da,map_one,one_mul,he] at ha
  rw [add_sub_right_comm]
  apply (w.map_add _ _).trans_lt
  exact max_lt ha (smaller_power hs hu he (by rw [hw.large ht h.mb.ne_zero,h.db]))

theorem direction [IsAlgClosed E] (hw : Place.Base K w) (h : Shape A B j d)
    (hs : 1 < w s) (hu : w u < w s ^ j) (hf : (curve A B u v).IsRoot s)
    (hz : z^(j+d) = 1) :
    ∃ t, (curve A B u v).IsRoot t ∧ w (z*s-t) < w s := by
  have h₁ := approximate hw h hs hu (show w (z*s) = w s by
    rw [map_mul,power_unit (Nat.add_pos_left h.hj _) hz,one_mul])
  rw [mul_pow,hz,one_mul] at h₁
  have h₂ := approximate hw h hs hu (t := s) rfl
  rw [w.map_sub_swap] at h₂
  obtain ⟨hm,hd⟩ := h.monic u v
  apply near_root hm
  rw [hd,curve_eval,root_equation hf,← sub_eq_add_neg]
  exact near_chain h₁ h₂

theorem leading_match (hw : Place.Base K w) (hs : 1 < w s) (hz : z^r = 1) (hr : 0 < r)
    (ht : w (z*s-t) < w s) {P Q : K[X]} (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree)
    (he : aeval t Q = aeval s P) :
    Q.natDegree = P.natDegree ∧
    algebraMap K E Q.leadingCoeff * z^P.natDegree = algebraMap K E P.leadingCoeff := by
  have hez : w (z*s) = w s := by rw [map_mul,power_unit hr hz,one_mul]
  rw [w.map_sub_swap,← hez] at ht
  have hts := (near_value ht).trans hez
  have ht' := hs.trans_eq hts.symm
  have hd : Q.natDegree = P.natDegree := by
    have h := congrArg w he
    rw [hw.large ht' (ne_zero_of_natDegree_gt hq),hw.large hs (ne_zero_of_natDegree_gt hp),hts] at h
    exact (pow_right_strictMono₀ hs).injective h
  refine ⟨hd,?_⟩
  let c := algebraMap K E Q.leadingCoeff
  let b := algebraMap K E P.leadingCoeff
  have hp' := leading hw hs P
  have hq' := leading hw ht' Q
  rw [hd,hts,he] at hq'
  rw [w.map_sub_swap] at hp'
  have hv := near_chain hp' hq'
  have hx := near_pow ht P.natDegree
  rw [hez,mul_pow] at hx
  have hy : w (c*t^P.natDegree - c*(z^P.natDegree*s^P.natDegree)) < w s^P.natDegree := by
    rw [← mul_sub,map_mul]
    exact (mul_le_of_le_one_left zero_le (hw _)).trans_lt hx
  have h₀ := near_chain hv hy
  rw [← mul_assoc,← sub_mul,map_mul,map_pow] at h₀
  by_contra hne
  have hz' : IsAlgebraic K z := .of_pow hr (by rw [hz]; exact isAlgebraic_one)
  have hh : IsAlgebraic K (b-c*z^P.natDegree) := (isAlgebraic_algebraMap _).sub
    ((isAlgebraic_algebraMap _).mul (hz'.pow _))
  rw [unit_alg hw hh (sub_ne_zero.mpr (Ne.symm hne)),one_mul] at h₀
  exact (lt_irrefl _ h₀)

end StanleyM3.HFT.Branch
