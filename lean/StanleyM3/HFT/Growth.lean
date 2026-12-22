module
public import StanleyM3.HFT.RootSizes
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Place
variable {K E : Type} [Field K] [Field E] [Algebra K E] {t s u v : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable {A B N Q : K[X]} {j d : ℕ}

def TopRate (K : Type) [Field K] [Algebra K E] (u t : E) (j : ℕ) : Prop :=
  ∃ R : K[X], R.natDegree = j ∧ R.leadingCoeff = -1 ∧ aeval t R = u

def LowerRate (K : Type) [Field K] [Algebra K E] (u t : E) (j : ℕ) : Prop :=
  ∀ W : ValuationSubring E, Base K W.valuation → 1 < W.valuation t →
    W.valuation u < W.valuation t ^ j

/-- No coprimality is assumed of the match. -/
structure Match (u t : E) (j d : ℕ) (N Q : K[X]) : Prop where
  den : Q ≠ 0
  num_le : N.natDegree ≤ j
  den_lt : Q.natDegree < d
  sign : N.natDegree = j → Q.natDegree = 0 → N.leadingCoeff = -Q.leadingCoeff
  eqn : aeval t N = u * aeval t Q

theorem Match.rates (h : Match u t j d N Q) : TopRate K u t j ∨ LowerRate K u t j := by
  by_cases hh : N.natDegree = j ∧ Q.natDegree = 0
  · left
    let c := Q.leadingCoeff
    have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr h.den
    have he : Q = C c := by
      unfold c leadingCoeff
      rw [hh.2]
      exact eq_C_of_natDegree_eq_zero hh.2
    refine ⟨N * C c⁻¹, ?_, ?_, ?_⟩
    · rw [natDegree_mul_C (inv_ne_zero hc),hh.1]
    · rw [leadingCoeff_mul,leadingCoeff_C,h.sign hh.1 hh.2,neg_mul,mul_inv_cancel₀ hc]
    · rw [map_mul,aeval_C,map_inv₀,h.eqn]
      conv_lhs => arg 1; arg 2; rw [he,aeval_C]
      rw [mul_inv_cancel_right₀ (by exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr hc)]
  right
  intro W b hl
  have hd : N.natDegree < j + Q.natDegree := by have := h.num_le; omega
  have h₁ : W.valuation (aeval t N) < W.valuation t ^ (j + Q.natDegree) := by
    by_cases hn : N = 0
    · rw [hn,map_zero,map_zero]
      exact pow_pos (zero_lt_one.trans hl) _
    rw [b.large hl hn]
    exact pow_lt_pow_right₀ hl hd
  rw [h.eqn,map_mul,b.large hl h.den,pow_add] at h₁
  exact lt_of_mul_lt_mul_right h₁ zero_le

theorem TopRate.bound (a : TopRate K u t j) (b : Base K w) (ht : w t ≤ 1) :
    w u ≤ 1 := by
  obtain ⟨R,_,_,rfl⟩ := a
  exact b.small ht R

theorem TopRate.exact (a : TopRate K u t j) (b : Base K w) (ht : 1 < w t) :
    w u = w t ^ j := by
  obtain ⟨R,hr,hc,rfl⟩ := a
  rw [b.large ht (leadingCoeff_ne_zero.mp (by rw [hc]; simp)),hr]

theorem bounded_value (b : Base K w) (ht : (curve A B u v).IsRoot t)
    (hl : w t ≤ 1) : w v ≤ max 1 (w u) := by
  rw [root_equation ht,w.map_neg]
  apply (w.map_add _ _).trans
  rw [map_mul]
  exact max_le_max (b.small hl _) (mul_le_of_le_one_right zero_le (b.small hl _))

theorem incompatible (h : Shape A B j d) (ht : (curve A B u v).IsRoot t)
    (hs : (curve A B u v).IsRoot s) (htr : Transcendental K s)
    (a : TopRate K u t j) (c : LowerRate K u s j) : False := by
  obtain ⟨W,b,hl⟩ := infinity htr
  have hu := c W b hl
  have hv := h.growth b hs hl hu
  have hj := h.hj
  have hd := h.hd
  rcases le_or_gt (W.valuation t) 1 with ht' | ht'
  · have hv' := bounded_value b ht ht'
    rw [max_eq_left (a.bound b ht'),hv] at hv'
    exact hv'.not_gt (one_lt_pow₀ hl (by omega))
  rw [a.exact b ht'] at hu
  obtain ⟨R,hr,hc,he⟩ := a
  have hv' := h.drop b ht ht' hr hc he
  rw [hv] at hv'
  exact hv'.not_ge (pow_le_pow_left₀ zero_le
    ((pow_lt_pow_iff_left₀ zero_le zero_le hj.ne').mp hu).le _)

variable [IsAlgClosed E]

theorem not_all_top (h : Shape A B j d) (ht : (curve A B u v).IsRoot t)
    (htr : Transcendental K t)
    (all : ∀ s, (curve A B u v).IsRoot s → TopRate K u s j) : False := by
  obtain ⟨W,b,hl⟩ := infinity htr
  have a := all t ht
  have hu := a.exact b hl
  have hj := h.hj
  have hd := h.hd
  have hu' : 1 < W.valuation u := hu.symm ▸ one_lt_pow₀ hl hj.ne'
  obtain ⟨hm,hf⟩ := h.monic u v
  have hz := value_zero (w := W.valuation) hm (c := W.valuation t) (by
    intro s hs
    have a' := all s hs
    have hl' : 1 < W.valuation s := lt_of_not_ge fun he => hu'.not_ge (a'.bound b he)
    exact (pow_left_inj₀ zero_le zero_le hj.ne').mp ((a'.exact b hl').symm.trans hu))
  obtain ⟨R,hr,hc,he⟩ := a
  have hv := h.drop b ht hl hr hc he
  rw [hf,curve_eval] at hz
  apply hz.not_lt
  apply lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt ?_ hv)
  apply lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt ?_ ?_)
  · exact (b.small (by simp) _).trans_lt (one_lt_pow₀ hl (by omega))
  · rw [map_mul,hu]
    exact (mul_le_of_le_one_right zero_le (b.small (by simp) _)).trans_lt
      (pow_lt_pow_right₀ hl (by omega))

theorem bounded_at_finite (h : Shape A B j d)
    (all : ∀ s, (curve A B u v).IsRoot s → LowerRate K u s j)
    (ht : (curve A B u v).IsRoot t) (W : ValuationSubring E)
    (b : Base K W.valuation) (hl : W.valuation t ≤ 1) : W.valuation u ≤ 1 := by
  by_contra! hu
  obtain ⟨s,hs,hl'⟩ := large_root (h.monic u v).1 (h.coeff_large b hu v)
  have hu' := all s hs W b hl'
  have hb := bounded_value b ht hl
  rw [max_eq_right hu.le,h.growth b hs hl' hu'] at hb
  exact hu'.not_ge ((pow_le_pow_right₀ hl'.le (Nat.le_add_right j d)).trans hb)

end StanleyM3.HFT.Place
