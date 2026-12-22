module
public import StanleyM3.HFT.Centered
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable [CharZero E] {π : R →+* E}
variable {M N F G : E[X]} {θ η α : E}

def normGap (M : E[X]) (θ : E) := C θ⁻¹ * M

/-- P is the parameter with the common translation subtracted, M is
the difference of the upper trees, θ is the constant correction. -/
structure Side (π : R →+* E) (r j n : ℕ) (α : E) (P M : E[X]) (θ : E) : Prop where
  dp : P.natDegree = n
  pos : 0 < n
  dm : 0 < M.natDegree
  cap : n+M.natDegree ≤ j
  lt : j < r
  lo : Over (lower π n) P
  lm : Over (lower π n) M
  lc : θ ∈ lower π n
  comp : L r (π ∘ p) M = 0
  edge : L r (π ∘ p) ((P-C α)*(M+C θ)) = 0

theorem Side.nonzero (h : Side π r j n α P M θ) (hi : Independent π r) : θ ≠ 0 := by
  intro e
  have he := h.edge
  rw [e,map_zero,add_zero,sub_mul,L_sub,L_mul,h.comp,mul_zero,sub_zero] at he
  have hd : (P*M).natDegree = n+M.natDegree := by
    rw [natDegree_mul (ne_zero_of_natDegree_gt (h.dp.symm ▸ h.pos))
      (ne_zero_of_natDegree_gt h.dm),h.dp]
  have ht := L_degree hi (hd.trans_lt (h.cap.trans_lt h.lt)) (h.lo.mul h.lm) he
  have := h.dm
  omega

structure Normal (π : R →+* E) (r j n : ℕ) (α : E) (P F : E[X]) : Prop where
  dp : P.natDegree = n
  pos : 0 < n
  cap : n+F.natDegree ≤ j
  lt : j < r
  lo : Over (lower π n) P
  lf : Over (lower π n) F
  comp : L r (π ∘ p) F = 0
  edge : L r (π ∘ p) ((P-C α)*(1+F)) = 0

theorem Side.normalize (h : Side π r j n α P M θ) (hi : Independent π r) :
    Normal π r j n α P (normGap M θ) := by
  have hn := h.nonzero hi
  refine ⟨h.dp,h.pos,by rw [normGap,natDegree_C_mul (inv_ne_zero hn)]; exact h.cap,h.lt,
    h.lo,(Over.const (inv_mem h.lc)).mul h.lm,by rw [normGap,L_mul,h.comp,mul_zero],?_⟩
  have e : 1+normGap M θ = C θ⁻¹ * (M+C θ) := by
    rw [normGap,mul_add,← map_mul,inv_mul_cancel₀ hn,map_one,add_comm]
  rw [e,mul_left_comm,L_mul,h.edge,mul_zero]

theorem Normal.value (h : Normal π r j n α P F) :
    L r (π ∘ p) (P*(1+F)) = -α := by
  have e := h.edge
  rw [sub_mul,L_sub,L_mul,L_add (1 : E[X]) F,L_one,h.comp] at e
  linear_combination e

theorem Normal.product (h : Normal π r j n α P F) : (P*(1+F)).natDegree ≤ j := by
  apply natDegree_mul_le.trans
  rw [h.dp]
  exact (Nat.add_le_add_left ((natDegree_add_le 1 F).trans
    (by rw [natDegree_one,max_eq_right (Nat.zero_le _)])) _).trans h.cap

theorem opposite (hi : Independent π r) (h : Normal π r j n α P F)
    (g : Normal π r j n α Q G) (hs : (P+Q).natDegree + j ≤ n+n) : G = -F := by
  let D := P*(1+F)-Q*(1+G)
  have hd : D.natDegree ≤ n := by
    have hl := (natDegree_sub_le _ _).trans (max_le h.product g.product)
    exact L_degree hi (hl.trans_lt h.lt)
      ((h.lo.mul ((Over.one _).add h.lf)).sub (g.lo.mul ((Over.one _).add g.lf)))
      (by rw [L_sub,h.value,g.value,sub_self])
  have ht : (P*(F+G)).natDegree ≤ n := by
    rw [show P*(F+G) = D-(P-Q)+(P+Q)*G by unfold D; ring]
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_sub_le _ _).trans (max_le hd ?_)) ?_
    · exact (natDegree_sub_le _ _).trans (max_le h.dp.le g.dp.le)
    · apply natDegree_mul_le.trans
      have := g.cap
      omega
  suffices F+G = 0 from eq_neg_of_add_eq_zero_right this
  by_contra hz
  rw [natDegree_mul (ne_zero_of_natDegree_gt (h.dp.symm ▸ h.pos)) hz,h.dp] at ht
  have he := eq_C_of_natDegree_eq_zero (by omega : (F+G).natDegree = 0)
  have hl : L r (π ∘ p) (F+G) = 0 := by rw [L_add,h.comp,g.comp,add_zero]
  rw [he,L_C,neg_eq_zero] at hl
  exact hz (he.trans (by rw [hl,map_zero]))

theorem square_completion {Q' : E[X]} (hi : Independent π r)
    (h : Side π r j n α P M θ)
    (g : Normal π r j n α Q F) (g' : Normal π r j n α Q' G)
    (hs : (P+Q).natDegree+j ≤ n+n) (hs' : (P+Q').natDegree+j ≤ n+n)
    (hc : c ≠ 0) (he : Q-Q' = C c * (M+C θ)) :
    L r (π ∘ p) (M^2) = -(θ^2) := by
  have e := g.edge
  have e' := g'.edge
  rw [opposite hi (h.normalize hi) g hs] at e
  rw [opposite hi (h.normalize hi) g' hs'] at e'
  have hd : L r (π ∘ p) ((Q-Q')*(1 + -normGap M θ)) = 0 := by
    rw [show Q-Q' = (Q-C α)-(Q'-C α) by ring,sub_mul,L_sub,e,e',sub_self]
  have hn := h.nonzero hi
  have hf : (M+C θ)*(1 + -normGap M θ) = C θ-C θ⁻¹*M^2 := by
    have ht : C θ⁻¹ * C θ = 1 := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
    unfold normGap
    linear_combination -M * ht
  rw [he,mul_assoc,hf,L_mul,L_sub,L_C,L_mul,mul_eq_zero] at hd
  have h₀ := hd.resolve_left hc
  field_simp at h₀
  linear_combination -h₀

end StanleyM3.HFT.Eliminate
