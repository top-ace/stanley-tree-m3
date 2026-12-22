module
public import StanleyM3.HFT.SixDirections
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch
variable {M D b B : ℕ}

theorem row_gap (hd : Direction M D k b j) (hp : 0 < b) (hr : r = M*b) :
    b < j ∧ D ≤ reverseCap k ∧ reverseCap k ≤ D+1 ∧
    Bstar M k b j + b*D < r ∧
    (D < reverseCap k → Bstar M k b j + b*(D+3) < r ∧ limit r k = b) := by
  have h₁ : D ≤ reverseCap k := by
    rcases hd with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl|rfl,_⟩|⟨rfl,rfl,rfl|rfl,_⟩ <;> decide
  have he := resultant_exponent_neg hd hp hr h₁ h₁ le_rfl
  rcases hd with ⟨rfl,rfl,rfl,_,_⟩|⟨rfl,rfl,rfl|rfl,_,_⟩|⟨rfl,rfl,rfl|rfl,_,_⟩ <;>
    norm_num [reverseCap,limit] at he ⊢ <;> try omega
  simp [Bstar]; omega

variable [IsAlgClosed E]
theorem Frame.diff_bound (f : Frame π r j k l m) (hx : x ∈ l+m) (hy : y ∈ l+m)
    (hw : Place.Base (lower π (j-1)) w) (htt : 1 < w t)
    (hu : 1 < w (π (p j))) (he : w (π (p j)) = w t^b)
    (hd : Direction M D k b j) (hr : r = M*b) (hp : 0 < b) :
    w ((x.D.map π-y.D.map π).eval t) ≤ w t^Bstar M k b j := by
  obtain ⟨ho,hk⟩ := (scale f.d f.sep f.hn).1 _ hx
  obtain ⟨ho',hk'⟩ := (scale f.d f.sep f.hn).1 _ hy
  have hs := short_of_max f.d.toSizes hx ho le_rfl
  have hs' := short_of_max f.d.toSizes hy ho' le_rfl
  let P := x.D.map π-y.D.map π
  have hdeg : P.natDegree ≤ j := diff_degree π (common f.d y hy ho' x hx ho)
  have hl : Eliminate.L j (π ∘ p) P = 0 := by
    rw [Eliminate.L_cut hdeg,← Eliminate.L_cut (hdeg.trans f.d.lt.le)]
    unfold P
    rw [Eliminate.L_sub,Eliminate.L_tree π ho.le,Eliminate.L_tree π ho'.le,sub_self]
  have e0 := sub_eq_zero.mp hl
  change w (P.eval t) ≤ _
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),
    pow_zero,mul_one,← e0]
  apply (w.map_add _ _).trans
  have hwidth := (width_core π hs hk).sub (width_core π hs' hk')
  have h₁ (i : ℕ) (hi : i ∈ Finset.Ico 1 (j+1)) :
      P.coeff i = (x.L.map π-y.L.map π).coeff i := by
    have hh := (Finset.mem_Ico.mp hi).1
    simp [P,D_eq,coeff_C,show i ≠ 0 by omega]
  have h₂ (i : ℕ) (hi : i ∈ Finset.Ico 1 (j+1)) :
      w (P.coeff i) ≤ w t^(b*k) := by
    rw [h₁ i hi,pow_mul,← he]
    exact width_value hwidth hw hu i
  have hbj := (row_gap hd hp hr).1
  apply max_le
  · apply w.map_sum_le
    intro i hi
    have hh := Finset.mem_Ico.mp hi
    have hv : w (π (p i)) ≤ w t^b := by
      by_cases h : i = j
      · exact h ▸ he.le
      exact (show w (π (p i)) ≤ 1 from hw ⟨_,Eliminate.lower_p π hh.1
        (show i ≤ j-1 by omega)⟩).trans (one_le_pow₀ htt.le)
    rw [map_mul]
    apply (mul_le_mul hv (h₂ i hi) zero_le zero_le).trans
    rw [← pow_add]
    apply pow_le_pow_right₀ htt.le
    rw [Bstar,mul_comm b k]
    split
    · rename_i hh
      have : k = 2 := by unfold Direction at hd; omega
      rw [this]; omega
    omega
  apply w.map_sum_le
  intro i hi
  have hh := Finset.mem_Ico.mp hi
  rw [map_mul,map_pow]
  unfold Bstar
  split
  · rename_i hM
    have hK : k = 2 := by unfold Direction at hd; omega
    rw [hK] at hk hk' h₂
    by_cases hh' : x.order-2*j ≤ i
    · rw [h₁ i hi]
      apply (mul_le_mul_of_nonneg_right ((drop_six hs hk hs' hk' (ho.trans ho'.symm)
        hw hu hh').trans_eq he) zero_le).trans
      rw [← pow_add]
      exact pow_le_pow_right₀ htt.le (by omega)
    apply (mul_le_mul_of_nonneg_right (h₂ i hi) zero_le).trans
    rw [← pow_add]
    subst M
    exact pow_le_pow_right₀ htt.le (by omega)
  apply (mul_le_mul_of_nonneg_right (h₂ i hi) zero_le).trans
  rw [← pow_add,mul_comm b k]
  exact pow_le_pow_right₀ htt.le (by omega)

end StanleyM3.HFT.Low
