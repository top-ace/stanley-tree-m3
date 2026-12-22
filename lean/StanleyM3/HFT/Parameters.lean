module
public import StanleyM3.HFT.Growth
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Place
variable {K E : Type} [Field K] [Field E] [Algebra K E] {t s u v : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable {A B : K[X]} {j d : ℕ}

theorem trans_root
    (hn : ∀ l m : E, IsAlgebraic K l → IsAlgebraic K m → v ≠ l * u + m)
    (ht : (curve A B u v).IsRoot t) : Transcendental K t := by
  intro ha
  apply hn _ _ (Unused.algebraic_eval ha B).neg (Unused.algebraic_eval ha A).neg
  rw [root_equation ht]
  ring

theorem polynomial_rep (hu : Transcendental K u) (ht : Transcendental K t)
    (h : LowerRate K u t j) {N Q : K[X]} (hq : Q ≠ 0) (he : aeval t N = u * aeval t Q)
    (hb : ∀ W : ValuationSubring E, Base K W.valuation →
      W.valuation t ≤ 1 → W.valuation u ≤ 1) :
    ∃ R : K[X], 0 < R.natDegree ∧ R.natDegree < j ∧ aeval t R = u ∧
      ∀ P S : K[X], aeval t P = u * aeval t S → P = R * S := by
  obtain ⟨R,hr⟩ := polynomial_of_bounded ht hq he hb
  have h₀ : aeval t Q ≠ 0 :=
    fun e => hq (transcendental_iff_injective.mp ht (e.trans (map_zero _).symm))
  rw [hr,mul_comm,map_mul] at he
  have e := mul_right_cancel₀ h₀ he
  have hl : 0 < R.natDegree := by
    by_contra! hm
    apply hu
    rw [← e,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hm),aeval_C]
    exact isAlgebraic_algebraMap _
  refine ⟨R,hl,?_,e,?_⟩
  · obtain ⟨W,b,hg⟩ := infinity ht
    have hh := h W b hg
    rw [← e,b.large hg (ne_zero_of_natDegree_gt hl)] at hh
    exact lt_of_not_ge fun hc => hh.not_ge (pow_le_pow_right₀ hg.le hc)
  · intro P S hp
    apply transcendental_iff_injective.mp ht
    rw [hp,map_mul,e]

end StanleyM3.HFT.Place

namespace StanleyM3.HFT
open Place
/-- Polynomial parameters, in a form that also identifies every unreduced
representation. One bounded match per root suffices. The argument does not
require algebraicity of v over K(u) or the bound d ≤ j. -/
theorem parameters {K E : Type} [Field K] [Field E] [Algebra K E] [IsAlgClosed E]
    {A B : K[X]} {j d : ℕ} {u v : E}
    (h : Shape A B j d) (hu : Transcendental K u)
    (hn : ∀ l m : E, IsAlgebraic K l → IsAlgebraic K m → v ≠ l * u + m)
    (all : ∀ t, (curve A B u v).IsRoot t → ∃ N Q : K[X], Match u t j d N Q)
    (t : E) (ht : (curve A B u v).IsRoot t) :
    ∃ R : K[X], 0 < R.natDegree ∧ R.natDegree < j ∧ aeval t R = u ∧
      ∀ P S : K[X], aeval t P = u * aeval t S → P = R * S := by
  have low : ∀ s, (curve A B u v).IsRoot s → LowerRate K u s j := by
    intro s hs
    obtain ⟨N,Q,hh⟩ := all s hs
    rcases hh.rates with ha | ha
    · exfalso
      apply not_all_top h hs (trans_root hn hs)
      intro z hz
      obtain ⟨_,_,hh'⟩ := all z hz
      exact hh'.rates.resolve_right (incompatible h hs hz (trans_root hn hz) ha)
    exact ha
  obtain ⟨_,_,hm⟩ := all t ht
  exact polynomial_rep hu (trans_root hn ht) (low t ht) hm.den hm.eqn
    (bounded_at_finite h low ht)
end StanleyM3.HFT
