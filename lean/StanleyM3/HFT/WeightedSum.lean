module
public import StanleyM3.HFT.LatticeFace
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.WeightFace
open Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {p q j k d r : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → K}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {t u y a : E}

theorem initial_term (hw : Place.Base K w) (hy : 1 < w y)
    (ha : IsAlgebraic K a) (hn : a ≠ 0) (ht : w (t-a*y^q) < w y^q)
    (i : ℕ × ℕ) (c : K) (b : E) (hb : w b < w y^(q*i.2)) :
    w (algebraMap K E c * (y^p)^i.1 * (t^i.2 + b) -
      algebraMap K E c * a^i.2 * y^(wt p q i)) < w y^(wt p q i) := by
  have he : w (a*y^q) = w y^q := by rw [map_mul,unit_alg hw ha hn,map_pow,one_mul]
  have hh := near_pow (ht.trans_eq he.symm) i.2
  rw [he,← pow_mul] at hh
  have hv : w (t^i.2+b-(a*y^q)^i.2) < w y^(q*i.2) := by
    rw [add_sub_right_comm]
    exact (w.map_add _ _).trans_lt (max_lt hh hb)
  rw [show algebraMap K E c*a^i.2*y^(wt p q i) =
       algebraMap K E c*(y^p)^i.1*(a*y^q)^i.2 by
         rw [wt,pow_add,pow_mul,pow_mul,mul_pow]; ring,← mul_sub,map_mul,map_mul,map_pow,map_pow,
    ← pow_mul,wt,pow_add]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left zero_le (hw c)) zero_le)
  exact mul_lt_mul_of_pos_left hv (pow_pos (zero_lt_one.trans hy) _)

theorem initial_sum (hw : Place.Base K w) (hy : 1 < w y) (ha : IsAlgebraic K a)
    (hs : ∀ i ∈ s, wt p q i ≤ d) (F : ℕ × ℕ → E)
    (ht : ∀ i ∈ s, w (F i - algebraMap K E (c i) * a^i.2 * y^(wt p q i)) < w y^(wt p q i))
    (hz : ∑ i ∈ s, F i = 0) :
    ∑ i ∈ s with wt p q i = d, algebraMap K E (c i) * a^i.2 = 0 := by
  let b := fun i => algebraMap K E (c i) * a^i.2
  have hal (i) : IsAlgebraic K (b i) := (isAlgebraic_algebraMap _).mul (ha.pow _)
  have hl (i) (hi : i ∈ s) :
      w (F i - (if wt p q i = d then b i else 0) * y^d) < w y^d := by
    rcases (hs i hi).eq_or_lt with e|e
    · rw [ite_eq_left e,← e]
      exact ht i hi
    rw [ite_eq_right e.ne,zero_mul,sub_zero]
    have hm : w (b i * y^(wt p q i)) < w y ^ d := by
      rw [map_mul,map_pow]
      exact (mul_le_of_le_one_left zero_le (trivial_alg hw (hal _))).trans_lt (pow_lt_pow_right₀ hy e)
    rw [← sub_add_cancel (F i) (b i * y^(wt p q i))]
    exact (w.map_add _ _).trans_lt (max_lt ((ht i hi).trans (pow_lt_pow_right₀ hy e)) hm)
  have h := w.map_sum_lt (pow_pos (zero_lt_one.trans hy) d).ne' hl
  rw [Finset.sum_sub_distrib,hz,zero_sub,w.map_neg,← Finset.sum_mul,map_mul,map_pow] at h
  rw [Finset.sum_filter]
  change ∑ i ∈ s, (if wt p q i = d then b i else 0) = 0
  by_contra hn
  have ha' : IsAlgebraic K (∑ i ∈ s, if wt p q i = d then b i else 0) := by
    rw [← mem_algebraicClosure_iff]
    apply sum_mem
    intro i _
    split
    · exact mem_algebraicClosure_iff.mpr (hal _)
    exact zero_mem _
  rw [unit_alg hw ha' hn,one_mul] at h
  exact lt_irrefl _ h

theorem weighted_degree (hp : 0 < p) (hq : 0 < q) (hco : p.Coprime q)
    (hne : s.Nonempty) (hb : ∀ i ∈ s, i.1 ≤ k ∧ 1 ≤ i.2 ∧ i.2 ≤ j)
    (hn : ∀ i ∈ s, c i ≠ 0) (hw : Place.Base K w) (hy : 1 < w y)
    (ha : IsAlgebraic K a) (ha' : a ≠ 0) (ht : w (t-a*y^q) < w y^q)
    (f : ℕ → E) (hf : ∀ b, 1 ≤ b → b ≤ j → w (f b) < w y^(q*b))
    (he : ∑ i ∈ s, algebraMap K E (c i) * (y^p)^i.1 * (t^i.2+f i.2) = 0) :
    (minpoly K ((a^p)⁻¹)).natDegree ≤ min (k/q) ((j-1)/p) := by
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s (wt p q) hne
  have rel := initial_sum hw hy ha hmax _
    (fun i hi => initial_term (p := p) hw hy ha ha' ht i (c i) (f i.2)
      (hf _ (hb i hi).2.1 (hb i hi).2.2)) he
  exact face_degree (s := s.filter (fun i => wt p q i = wt p q m)) (d := wt p q m) (c := c) hp hq hco ⟨m,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
    (fun _ hi => hb _ (Finset.mem_filter.mp hi).1) (fun _ hi => hn _ (Finset.mem_filter.mp hi).1)
    (fun _ hi => (Finset.mem_filter.mp hi).2) ha' rel
end StanleyM3.HFT.WeightFace
