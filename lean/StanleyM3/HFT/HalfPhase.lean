module
public import StanleyM3.HFT.HalfLine
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable {a b e : E} {c g : K}

/-- The principal term a*t^i has residue c. -/
def Phase (w : Valuation E Γ) (a t : E) (i : ℕ) (c : K) :=
  c ≠ 0 ∧ w (a*t^i - algebraMap K E c) < 1

theorem Phase.norm (hw : Place.Base K w) (h : Phase w a t i c) :
    w a * w t ^ i = 1 := by
  rw [← map_pow,← map_mul]
  exact (near_value (h.2.trans_eq (hw.eq h.1).symm)).trans (hw.eq h.1)

theorem Phase.compare (hw : Place.Base K w) (hs : 1 < w s)
    (hr : 0 < r) (hz : z^r = 1) (ht : w (z*s-t) < w s)
    (h₁ : Phase w a s i c) (h₂ : Phase w a t n g) :
    i = n ∧ z^i = algebraMap K E (g/c) := by
  have hsz : w (z*s) = w s := by rw [map_mul,power_unit hr hz,one_mul]
  have ht' := near_value ((w.map_sub_swap _ _).trans_lt (ht.trans_eq hsz.symm))
  have hts := ht'.trans hsz
  have ha : w a ≠ 0 := left_ne_zero_of_mul (show w a * w s^i ≠ 0 by rw [h₁.norm hw]; simp)
  have hi := h₂.norm hw
  rw [hts] at hi
  obtain rfl := (pow_right_strictMono₀ hs).injective (mul_left_cancel₀ ha ((h₁.norm hw).trans hi.symm))
  have h₀ : w (a*(z*s)^i-a*t^i) < 1 := by
    have h := near_pow (ht.trans_eq hts.symm) i
    rw [hts] at h
    rw [← mul_sub,map_mul]
    exact (mul_lt_mul_of_pos_left h (pos_iff_ne_zero.mpr ha)).trans_eq (h₁.norm hw)
  have h₃ := near_scale (z := z^i) (by rw [map_pow,power_unit hr hz,one_pow]) h₁.2
  rw [w.map_sub_swap,show z^i*(a*s^i) = a*(z*s)^i by ring] at h₃
  have hv := near_chain h₃ (near_chain h₀ h₂.2)
  refine ⟨rfl,?_⟩
  rw [map_div₀,eq_div_iff ((map_ne_zero_iff _ (algebraMap K E).injective).mpr h₁.1)]
  by_contra hn
  have hal : IsAlgebraic K z := .of_pow hr (by rw [hz]; exact isAlgebraic_one)
  have he := unit_alg hw (((hal.pow i).mul (isAlgebraic_algebraMap c)).sub
    (isAlgebraic_algebraMap g)) (sub_ne_zero.mpr hn)
  exact hv.ne he

theorem short_phase [CharZero K] (hc : Cyclotomic K) (hw : Place.Base K w) (hs : 1 < w s)
    (hj : 0 < j) (hz : IsPrimitiveRoot z (2*j)) (ht : w (z*s-t) < w s)
    {a₁ a₂ : K} (h₁ : Phase w (u+algebraMap K E c) s i (a₁ : K))
    (h₂ : Phase w (u+algebraMap K E g) t n (a₂ : K))
    (hi : 0 < i) (hi' : i < j) (hn : 0 < n) : False := by
  have hr : 0 < 2*j := by omega
  have he : w (z*s) = w s := by rw [map_mul,power_unit hr hz.pow_eq_one,one_mul]
  have ht' : 1 < w t := hs.trans_eq (he.symm.trans
    (near_value ((w.map_sub_swap _ _).trans_lt (ht.trans_eq he.symm))).symm)
  have lt {x y : Γ} (h : x*y = 1) (hy : 1 < y) : x < 1 :=
    lt_of_not_ge fun hx => hy.not_ge ((le_mul_of_one_le_left zero_le hx).trans h.le)
  have h₃ := lt (h₁.norm hw) (one_lt_pow₀ hs hi.ne')
  have h₄ := lt (h₂.norm hw) (one_lt_pow₀ ht' hn.ne')
  have eq : c = g := by
    by_contra hne
    have hh := (w.map_sub _ _).trans_lt (max_lt h₃ h₄)
    rw [add_sub_add_left_eq_sub,← map_sub,hw.eq (sub_ne_zero.mpr hne)] at hh
    exact lt_irrefl _ hh
  subst g
  have hh := (h₁.compare hw hs hr hz.pow_eq_one ht h₂).2
  have hd := Nat.le_of_dvd (by omega : 0 < 2*i) (pure_power hc hr hz hh)
  omega

theorem top_phase (hw : Place.Base K w) (ht : 1 < w t) (hu : 1 < w u)
    (hm : B.Monic) (hd : B.natDegree = j) (hN : N.natDegree ≤ j)
    (he : u * (u + aeval t B) = -aeval t N) :
    Phase w (-u)⁻¹ t j (1:K) := by
  have h₁ : w (u+aeval t B) < w t^j := by
    have hne := zero_lt_one.trans hu
    apply lt_of_mul_lt_mul_left _ hne.le
    rw [← map_mul,he,w.map_neg]
    apply lt_of_le_of_lt _ (lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans ht) j) hu)
    by_cases h : N = 0
    · rw [h,map_zero,map_zero]; exact zero_le
    rw [hw.large ht h]
    exact pow_le_pow_right₀ ht.le hN
  have h₂ : w (aeval t B-t^j) < w t^j := by
    have hh := leading hw ht B
    rwa [hm.leadingCoeff,map_one,one_mul,hd] at hh
  have hh : w (t^j - -u) < w t^j := by
    rw [show t^j - -u = (u+aeval t B)-(aeval t B-t^j) by ring]
    exact (w.map_sub _ _).trans_lt (max_lt h₁ h₂)
  have eq := near_value ((w.map_sub_swap _ _).trans_lt (hh.trans_eq (map_pow w t j).symm))
  have hn : -u ≠ 0 := neg_ne_zero.mpr (w.pos_iff.mp (zero_lt_one.trans hu))
  refine ⟨one_ne_zero,?_⟩
  rw [map_one,show (-u)⁻¹*t^j-1 = (-u)⁻¹*(t^j - -u) by rw [mul_sub,inv_mul_cancel₀ hn],
    map_mul,map_inv₀,inv_mul_lt_iff₀ (w.pos_iff.mpr hn),mul_one,eq,map_pow]
  exact hh

end StanleyM3.HFT.Half
