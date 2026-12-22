module
public import StanleyM3.HFT.FactorIdentities
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable {H : IntermediateField K E}

theorem Form.square (h : Form n c β γ A B P Q) :
    (P-Q)^2 = (C (c^2)*B)^2 + C (4*c^2) * A +
      C (2*c^4*β)*B + C (c^4*β^2+4*c^2*γ) := by
  rw [show (P-Q)^2 = (P+Q)^2-4*(P*Q) by ring,h.sum,h.prod]
  simp only [map_pow,map_add,map_mul,map_ofNat]
  ring

variable [CharZero E]

theorem Form.over_diff (h : Form n c β γ A B P Q)
    (hc : c ∈ H) (ha : ∀ k, n ≤ k → A.coeff k ∈ H)
    (hb : Over H B) (hd : B.natDegree < n) : Over H (P-Q) := by
  have hp := h.pos
  have he : (P-Q).coeff n = 2*c := by
    rw [coeff_sub,show P.coeff n = c by rw [← h.dp,← leadingCoeff,h.lp],
      show Q.coeff n = -c by rw [← h.dq,← leadingCoeff,h.lq]]
    ring
  have hdeg : (P-Q).natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_sub_le P Q).trans (by rw [h.dp,h.dq,max_self]))
    (by rw [he]; exact mul_ne_zero (by norm_num) h.nz)
  have h₂ : (2 : E) ∈ H := by simp
  apply square_low hdeg
  · rw [leadingCoeff,hdeg,he]
    exact mul_mem h₂ hc
  intro k hk
  rw [h.square,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (hd.trans_le hk),mul_zero,add_zero,coeff_C,
    ite_eq_right (by omega),add_zero]
  have hB := (Over.const (pow_mem hc 2)).mul hb
  have h₄ : (4 : E) ∈ H := by simpa only [show (2:E)+2 = 4 by norm_num] using add_mem h₂ h₂
  rw [sq]
  exact add_mem (hB.mul hB _) (mul_mem (mul_mem h₄ (pow_mem hc 2)) (ha _ hk))

def shift (c β : E) := c^2*β/2

theorem Form.centered (h : Form n c β γ A B P Q)
    (hc : c ∈ H) (ha : ∀ k, n ≤ k → A.coeff k ∈ H)
    (hb : Over H B) (hd : B.natDegree < n) : Over H (P-C (shift c β)) := by
  have hh := h.over_diff hc ha hb hd
  have he : P-C (shift c β) = C (2:E)⁻¹ * ((P-Q)+C (c^2)*B) := by
    have e : C (2:E) * (P-C (shift c β)) = (P-Q)+C (c^2)*B := by
      have hs : C (2:E) * C (shift c β) = C (c^2)*C β := by
        rw [← map_mul,← map_mul,shift]
        congr 1; ring
      rw [mul_sub,hs,map_ofNat]
      linear_combination h.sum
    rw [← e,← mul_assoc,← map_mul,inv_mul_cancel₀ (by norm_num),map_one,one_mul]
  rw [he]
  have h₂ : (2 : E) ∈ H := by simp
  exact (Over.const (inv_mem h₂)).mul (hh.add ((Over.const (pow_mem hc 2)).mul hb))
end StanleyM3.HFT.Eliminate
