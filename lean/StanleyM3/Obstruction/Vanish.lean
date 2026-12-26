module
public import StanleyM3.Obstruction.Window

/-! Evaluation at x₀ cannot cancel the lowest z exponent in the weight
interval. At that exponent the interval permits only one x exponent. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] {w : Window} {ε : Bool} {W d i j : ℕ}
variable {S T : K[X]}

theorem Window.allowed.unique (h : w.allowed W d i) (h' : w.allowed W j i) : d = j := by
  have hl := h.1
  have hu := h.2.1
  have hl' := h'.1
  have hu' := h'.2.1
  have := w.s₀s
  rw [Nat.mul_succ w.a (w.n+2)] at hu hu'
  rcases lt_trichotomy d j with h₁|h₁|h₁
  · have hz : w.a*(d+1) ≤ w.a*j := Nat.mul_le_mul_left _ h₁
    rw [Nat.mul_succ] at hz
    omega
  · exact h₁
  have hz : w.a*(j+1) ≤ w.a*d := Nat.mul_le_mul_left _ h₁
  rw [Nat.mul_succ] at hz
  omega

theorem translate_term (a : K) (ε : Bool) (d i : ℕ) :
    (term ε d i a).comp (X+1) =
      C a * (x₀ ε).comp (X+1) ^ (d-i) * X^i := by
  rw [term,mul_comp,mul_comp,C_comp,pow_comp,pow_comp,sub_comp,X_comp,one_comp,
    add_sub_cancel_right]

theorem term_initial (a : K) (ε : Bool) (d i : ℕ) :
    ((term ε d i a).comp (X+1)).coeff i = a * (-1)^(d-i) := by
  rw [translate_term,coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,coeff_C_mul,
    coeff_zero_eq_eval_zero,eval_pow,eval_comp]
  cases ε <;> simp [x₀]

theorem piece_initial {A : ℕ → K} (h : ∀ j < i, j ≤ d → A j = 0) :
    ((piece ε d A).comp (X+1)).coeff i =
      if i ≤ d then A i * (-1)^(d-i) else 0 := by
  rcases le_or_gt i d with hi|hi
  · rw [piece,Polynomial.sum_comp,finsetSum_coeff,
      sum_eq_single_of_mem i (mem_range.mpr (by omega)),ite_eq_left hi,term_initial]
    intro j hj hne
    rcases lt_or_gt_of_ne hne with he|he
    · simp [term,h j he (Nat.le_of_lt_succ (mem_range.mp hj))]
    rw [translate_term,coeff_mul_X_pow',ite_eq_right he.not_ge]
  rw [piece_zero (fun j hj => h j (hj.trans_lt hi) hj),zero_comp,coeff_zero,ite_eq_right hi.not_ge]

theorem interval_injective {A : ℕ → ℕ → K}
    (h : ∀ d ≤ w.n+2, ∀ i ≤ d, A d i ≠ 0 → w.allowed W d i)
    (he : collected w A = 0) : ∀ d ≤ w.n+2, ∀ i ≤ d, A d i = 0 := by
  by_contra! hn
  have hex : ∃ i, ∃ d ≤ w.n+2, i ≤ d ∧ A d i ≠ 0 := by
    obtain ⟨d,hd,i,hi,h₀⟩ := hn
    exact ⟨i,d,hd,hi,h₀⟩
  let i := Nat.find hex
  obtain ⟨d,hd,hi,h₀⟩ := Nat.find_spec hex
  have he' : ((collected w A).comp (X+1)).coeff i = 0 := by rw [he,zero_comp,coeff_zero]
  have hp (l : ℕ) (hl : l ≤ w.n+2) (j : ℕ) (hj : j < i) (hj' : j ≤ l) : A l j = 0 :=
    by_contra fun ha => hj.not_ge (Nat.find_min' hex ⟨l,hl,hj',ha⟩)
  rw [collected,Polynomial.sum_comp,finsetSum_coeff,sum_eq_single_of_mem d (mem_range.mpr (by omega))] at he'
  · rw [piece_initial (hp d hd),ite_eq_left hi] at he'
    exact mul_ne_zero h₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he'
  intro l hl hne
  have hl' := Nat.le_of_lt_succ (mem_range.mp hl)
  rw [piece_initial (hp l hl')]
  split
  · rename_i hil
    have hz : A l i = 0 := by
      by_contra hz
      exact hne ((h l hl' i hil hz).unique (h d hd i hi h₀))
    rw [hz,zero_mul]
  rfl

theorem Book.zero (h : Book w W S T) (he : S = 0) : T = 0 := by
  rcases le_or_gt W w.s with hw|hw
  · obtain ⟨c,hc,hd⟩ := h.low hw
    have hn : (w.weightBit : K[X]) ≠ 0 := by
      unfold Window.weightBit
      split <;> simp
    have hz := (mul_eq_zero.mp (hc.symm.trans he)).resolve_right (pow_ne_zero _ hn)
    rw [hd,hz,mul_zero,zero_mul]
  obtain ⟨A,hA,hS,hT⟩ := h.high hw
  have hz := interval_injective hA (hS.symm.trans he)
  rw [hT,collectedDx]
  exact sum_eq_zero fun d hd => pieceDx_zero (hz d (Nat.le_of_lt_succ (mem_range.mp hd)))

theorem twoDegrees_zero (ε : Bool) (n A k W : ℕ) :
    TwoDegrees ε n A k W (0:K[X]) 0 := by
  refine ⟨fun _ => 0,fun _ => 0,fun _ _ h => (h rfl).elim,fun _ _ h => (h rfl).elim,?_,?_⟩
  · simp [piece,term]
  simp [pieceDx,termDx]

end StanleyM3.Obstruction
