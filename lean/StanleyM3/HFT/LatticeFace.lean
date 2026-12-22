module
public import StanleyM3.HFT.Remaining
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.WeightFace
open Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {p q j k d r : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → K}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {t u y a : E}

def wt (p q : ℕ) (i : ℕ × ℕ) := p*i.1+q*i.2
def step (p : ℕ) (m i : ℕ × ℕ) := (m.2-i.2)/p

theorem lattice (hp : 0 < p) (_hq : 0 < q) (hco : p.Coprime q)
    {m i : ℕ × ℕ} (he : wt p q m = wt p q i) (hi : i.2 ≤ m.2) :
    m.2 = i.2+p*step p m i ∧ i.1 = m.1+q*step p m i := by
  unfold wt at he
  have hh : q*(m.2-i.2) = p*(i.1-m.1) := by rw [Nat.mul_sub,Nat.mul_sub]; omega
  have hd := hco.dvd_of_dvd_mul_left (show p ∣ q*(m.2-i.2) by rw [hh]; exact dvd_mul_right _ _)
  have e : p*step p m i = m.2-i.2 := Nat.mul_div_cancel' hd
  refine ⟨by omega,?_⟩
  have he' : p*(q*step p m i) = p*(i.1-m.1) := by rw [mul_left_comm,e,hh]
  have hl : m.1 ≤ i.1 := by
    have := Nat.mul_le_mul_left q hi
    exact Nat.le_of_mul_le_mul_left (by omega) hp
  have := Nat.mul_left_cancel hp he'
  omega

theorem face_degree (hp : 0 < p) (hq : 0 < q) (hco : p.Coprime q)
    (hne : s.Nonempty) (hb : ∀ i ∈ s, i.1 ≤ k ∧ 1 ≤ i.2 ∧ i.2 ≤ j)
    (hn : ∀ i ∈ s, c i ≠ 0) (hw : ∀ i ∈ s, wt p q i = d)
    (ha : a ≠ 0) (he : ∑ i ∈ s, algebraMap K E (c i) * a^i.2 = 0) :
    (minpoly K ((a^p)⁻¹)).natDegree ≤ min (k/q) ((j-1)/p) := by
  classical
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s Prod.snd hne
  have h (i) (hi : i ∈ s) :=
    lattice hp hq hco ((hw m hm).trans (hw i hi).symm) (hmax i hi)
  let f : K[X] := ∑ i ∈ s, C (c i) * X ^ step p m i
  have hf : f ≠ 0 := by
    have hc : f.coeff 0 = c m := by
      unfold f
      rw [finsetSum_coeff,Finset.sum_eq_single_of_mem m hm]
      · simp [step]
      intro i hi hm'
      have hs : step p m i ≠ 0 := by
        intro hz
        have e := h i hi
        rw [hz,mul_zero,mul_zero,add_zero,add_zero] at e
        exact hm' (Prod.ext e.2 e.1.symm)
      rw [coeff_C_mul,coeff_X_pow,ite_eq_right (by omega),mul_zero]
    intro hz
    rw [hz,coeff_zero] at hc
    exact hn _ hm hc.symm
  have hl : f.natDegree ≤ min (k/q) ((j-1)/p) := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow,le_min_iff,Nat.le_div_iff_mul_le hq,Nat.le_div_iff_mul_le hp,
      Nat.mul_comm _ q,Nat.mul_comm _ p]
    have := h i hi
    have := hb m hm
    have := hb i hi
    omega
  have hv : aeval (a^p)⁻¹ f = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero m.2 ha)
    rw [mul_zero,← he]
    unfold f
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul,aeval_C,map_pow,aeval_X,inv_pow,← pow_mul]
    conv_lhs => arg 1; rw [(h i hi).1,pow_add]
    field_simp
  exact (natDegree_le_of_dvd (minpoly.dvd K _ hv) hf).trans hl
end StanleyM3.HFT.WeightFace
