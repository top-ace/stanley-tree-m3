module
public import StanleyM3.HFT.HalfPhase
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

def rem (j : ℕ) (B N : K[X]) :=
  C (N.coeff j)*B-N-C ((N.coeff j)^2)

theorem rem_degree (hj : 0 < j) (hm : B.Monic) (hd : B.natDegree = j)
    (hN : N.natDegree ≤ j) : (rem j B N).natDegree < j := by
  rw [rem,natDegree_sub_C]
  have h₁ := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le (N.coeff j) B).trans hd.le) hN)
  apply h₁.lt_of_ne
  intro e
  have hz : (C (N.coeff j)*B-N).coeff j ≠ 0 := by
    nth_rw 2 [← e]
    rw [← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (e.symm ▸ hj))
  apply hz
  rw [coeff_sub,coeff_C_mul,show B.coeff j = 1 by rw [← hd,← leadingCoeff,hm.leadingCoeff],
    mul_one,sub_self]

theorem small_lead (hw : Place.Base K w) (ht : 1 < w t) (hj : 0 < j)
    (hm : B.Monic) (hd : B.natDegree = j) {a b : E} (ha : a ≠ 0) (hb : w b ≤ 1)
    (he : a * (aeval t B + b) = aeval t P) (hp : P.natDegree < j) :
    P ≠ 0 ∧ Phase w a t (j-P.natDegree) P.leadingCoeff := by
  have h₁ : w (aeval t B+b-t^j) < w t ^ j := by
    have hh := leading hw ht B
    rw [hm.leadingCoeff,map_one,one_mul,hd] at hh
    rw [add_sub_right_comm]
    exact (w.map_add _ _).trans_lt (max_lt hh (hb.trans_lt (one_lt_pow₀ ht hj.ne')))
  have eq := near_value (h₁.trans_eq (map_pow w t j).symm)
  rw [map_pow] at eq
  have hv := congrArg w he
  rw [map_mul,eq] at hv
  have hne : P ≠ 0 := by
    intro hz
    rw [hz,map_zero,map_zero] at hv
    exact (mul_pos (w.pos_iff.mpr ha) (pow_pos (zero_lt_one.trans ht) j)).ne' hv
  rw [hw.large ht hne] at hv
  refine ⟨hne,leadingCoeff_ne_zero.mpr hne,?_⟩
  have h₂ : w (a*t^j - aeval t P) < w t ^ P.natDegree := by
    rw [← he,← mul_sub,map_mul,w.map_sub_swap]
    exact (mul_lt_mul_of_pos_left h₁ (w.pos_iff.mpr ha)).trans_eq hv
  have h₃ := near_chain h₂ (leading hw ht P)
  apply lt_of_mul_lt_mul_right _ (zero_le : 0 ≤ w t ^ P.natDegree)
  rw [one_mul,← map_pow,← map_mul,sub_mul,mul_assoc,← pow_add,Nat.sub_add_cancel hp.le,map_pow w t]
  exact h₃

theorem bounded_phase (hw : Place.Base K w) (ht : 1 < w t) (hj : 0 < j)
    (hu : Transcendental K u) (hl : w u ≤ 1)
    (hm : B.Monic) (hd : B.natDegree = j) (hN : N.natDegree ≤ j)
    (he : u * (u + aeval t B) = -aeval t N)
    (hr : (rem j B N).natDegree = 0 → rem j B N = 0) :
    ∃ (b c : K) (i : ℕ), 0 < i ∧ i < j ∧ Phase w (u+algebraMap K E b) t i c := by
  let b := N.coeff j
  have ha : u+algebraMap K E b ≠ 0 := by
    intro h
    exact hu (by rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_algebraMap b).neg)
  have hp := rem_degree hj hm hd hN
  obtain ⟨hn,hph⟩ := small_lead hw ht hj hm hd ha (w.map_sub_le hl (hw b))
    (P := rem j B N) (by
      rw [rem,map_sub,map_sub,map_mul,aeval_C,aeval_C,map_pow]
      unfold b
      linear_combination he) hp
  have h₀ := mt hr hn
  exact ⟨b,_,_,by omega,by omega,hph⟩
end StanleyM3.HFT.Half
