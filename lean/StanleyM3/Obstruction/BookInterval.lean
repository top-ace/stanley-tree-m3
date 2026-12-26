module
public import StanleyM3.Obstruction.Equation

/-! Original weight bounds for T after cancelling the small factor.
When η=1 the upper bound is sharpened by one occurrence of p_(a−k). -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {w : Window} {ν : Exp} {D T F : R} {d i : ℕ}

theorem row_coeff (w : Window) (ν : Exp) (f : R) (hi : i ≤ d) :
    ((rowPoly w ν f d).coeff (d-i)).eval 2 = pick w ν f d i := by
  rw [rowPoly,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · rw [coeff_mul_C,coeff_C_mul_X_pow,ite_eq_left rfl,eval_mul,eval_C,eval_pow,eval_sub,eval_X,
      eval_one,show (2:ℚ)-1=1 by norm_num,one_pow,mul_one]
  intro j hj hj'
  have := mem_range.mp hj
  rw [coeff_mul_C,coeff_C_mul_X_pow,ite_eq_right (by omega),zero_mul]

theorem Equation.high_eq (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (hi : i ≤ d) :
    pick w ν F d i = pick w ν (T*factor w w.η) d i := by
  have he : D.coeff ν = 0 := by
    by_contra he
    exact hs.not_ge (coeff_weight_le h.minor he)
  rw [← row_coeff _ _ _ hi,← row_coeff _ _ _ hi,h.eq,row_add,minor_power hν h.minor hk,
    he,map_zero,map_zero,zero_mul,zero_mul,add_zero]

theorem Equation.high_noextra (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (hi : i ≤ d) (hη : w.η = false) :
    pick w ν F d i = pick w ν T d i := by
  rw [h.high_eq hν hk hs hi,factor,hη]
  simp

theorem Equation.high_bottom (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (d : ℕ) :
    pick w ν F d 0 = pick w ν T d 0 := by
  rw [h.high_eq hν hk hs (Nat.zero_le d)]
  cases he : w.η <;> simp [factor,mul_add,pick_add,pick_z_zero hν]

theorem Equation.high_step (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (hi : i ≤ d) (hη : w.η = true) :
    pick w ν F (d+1) (i+1) = pick w ν T (d+1) (i+1) + pick w ν T d i := by
  rw [h.high_eq hν hk hs (Nat.succ_le_succ hi),factor,ite_eq_left hη,mul_add,mul_one,
    pick_add,pick_z]

theorem Equation.high_lower (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (hi : i ≤ d) (hn : pick w ν T d i ≠ 0) :
    w.a*(w.n+2) + w.s + w.k*i < orig ν + w.a*d := by
  induction i generalizing d with
  | zero => exact h.lower_of_pick hi ((h.high_bottom hν hk hs d).trans_ne hn)
  | succ i ih =>
    by_cases hf : pick w ν F d (i+1) = 0
    · cases he : w.η with
      | false => exact (hn ((h.high_noextra hν hk hs hi he).symm.trans hf)).elim
      | true =>
        obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
        have hi' : i ≤ d := by omega
        rw [h.high_step hν hk hs hi' he] at hf
        have hz : pick w ν T d i ≠ 0 := by intro hz; rw [hz,add_zero] at hf; exact hn hf
        have := ih hi' hz
        rw [Nat.mul_succ w.k i,Nat.mul_succ w.a d]
        have := w.half
        omega
    exact h.lower_of_pick hi hf

/-- Vanishing of all degree-m terms at the specified nonfree monomial. -/
def NoTop (w : Window) (ν : Exp) (T : R) : Prop :=
  ∀ i ≤ w.n+3, pick w ν T (w.n+3) i = 0

theorem Equation.tight_upper (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (hη : w.η = true) (hz : NoTop w ν T)
    (hd : d ≤ w.n+2) (hi : i ≤ d) (hn : pick w ν T d i ≠ 0) :
    orig ν + w.a*(d+1) ≤ w.a*(w.n+3) + w.s₀ + w.k*(i+1) := by
  suffices ∀ t d i, d+t=w.n+3 → i ≤ d → pick w ν T d i ≠ 0 →
      orig ν + w.a*(d+1) ≤ w.a*(w.n+3) + w.s₀ + w.k*(i+1) by
    exact this (w.n+3-d) d i (by omega) hi hn
  intro t
  induction t with
  | zero =>
    intro l j hl hj hne
    rw [Nat.add_zero] at hl
    exact (hne (by rw [hl]; exact hz _ (by omega))).elim
  | succ t ih =>
    intro l j hl hj hne
    by_cases hf : pick w ν F (l+1) (j+1) = 0
    · rw [h.high_step hν hk hs hj hη] at hf
      have hh : pick w ν T (l+1) (j+1) ≠ 0 := by intro he; rw [he,zero_add] at hf; exact hne hf
      have he := ih (l+1) (j+1) (by omega) (by omega) hh
      rw [Nat.mul_succ w.a (l+1),Nat.mul_succ w.k (j+1)] at he
      have := w.half
      omega
    exact h.upper_of_pick (Nat.succ_le_succ hj) hf

theorem Equation.allowed (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (hz : NoTop w ν T)
    (hd : d ≤ w.n+2) (hi : i ≤ d) (hn : pick w ν T d i ≠ 0) :
    w.allowed (orig ν) d i := by
  refine ⟨h.high_lower hν hk hs hi hn,?_⟩
  cases he : w.η with
  | false => exact ⟨h.upper_of_pick hi ((h.high_noextra hν hk hs hi he).trans_ne hn),by simp⟩
  | true =>
    have hh := h.tight_upper hν hk hs he hz hd hi hn
    rw [Nat.mul_succ w.a d,Nat.mul_succ w.k i] at hh
    have := w.half
    refine ⟨by omega,fun _ => ?_⟩
    rw [Nat.mul_succ w.a (w.n+2)] at hh
    have := w.s₀s
    omega

/-- Full small-branch bookkeeping for a fixed nonfree monomial. -/
theorem Equation.book (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hz : NoTop w ν T) :
    Book w (orig ν) (collected w (pick w ν T)) (collectedDx w (pick w ν T)) :=
  ⟨fun hs => ⟨_,h.low_value hν hk hs,h.low_derivative hν hk hs⟩,
    fun hs => ⟨_,fun _ hd _ hi hn => h.allowed hν hk hs hz hd hi hn,rfl,rfl⟩⟩

end StanleyM3.Obstruction
