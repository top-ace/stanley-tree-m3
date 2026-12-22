module
public import StanleyM3.HFT.SignedEdge
public import Mathlib.Algebra.MvPolynomial.PDeriv
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

def raw (r : ℕ) (F : R[X]) := (∑ i ∈ Finset.Ico 1 (r+1), p i * F.coeff i) - F.coeff 0

theorem raw_map (π : R →+* E) (r : ℕ) (F : R[X]) :
    π (raw r F) = L r (π ∘ p) (F.map π) := by
  simp only [raw,L,map_sub,map_sum,map_mul,coeff_map,Function.comp_apply]

variable {F J : R[X]} {a : R}

theorem coeff_sum (hd : F.natDegree ≤ r) :
    (∑ i ∈ Finset.Ico 1 (r+1), F.coeff i) = F.eval 1 - F.eval 0 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd) 1,
    Finset.sum_range_eq_add_Ico _ (by omega),← coeff_zero_eq_eval_zero]
  simp

theorem raw_bar (hd : F.natDegree ≤ r) :
    barR (raw r F) = X * barR (F.eval 1 - F.eval 0) - barR (F.eval 0) := by
  rw [raw,map_sub,map_sum,← coeff_sum hd,map_sum,Finset.mul_sum,← coeff_zero_eq_eval_zero]
  simp only [map_mul,show ∀ k, barR (p k) = X from fun k => by simp [p,barR]]

open MvPolynomial in
theorem raw_derivative (hd : F.natDegree ≤ r) (hi : 1 ≤ i) (hr : i ≤ r) :
    barR (pderiv i (raw r F)) = barR (F.coeff i) +
      Polynomial.X * barR (pderiv i (F.eval 1 - F.eval 0)) - barR (pderiv i (F.eval 0)) := by
  have he : (∑ k ∈ Finset.Ico 1 (r+1), F.coeff k * pderiv i (p k)) = F.coeff i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_Ico.mpr ⟨hi,by omega⟩)]
    · rw [p,pderiv_X_self,mul_one]
    · intro k _ h
      rw [p,pderiv_X_of_ne h,mul_zero]
  rw [raw,map_sub,map_sum]
  simp only [Derivation.leibniz,smul_eq_mul]
  rw [Finset.sum_add_distrib,he,map_sub,map_add,add_comm,← coeff_sum hd,map_sum,
    map_sum,map_sum,Finset.mul_sum,← coeff_zero_eq_eval_zero]
  simp only [map_mul,show ∀ k, barR (p k) = Polynomial.X from fun k => by simp [p,barR]]

theorem square_vanish (ha : barR a = 0) (i : ℕ) :
    barR (MvPolynomial.pderiv i (a^2)) = 0 := by
  rw [sq,Derivation.leibniz]
  simp [smul_eq_mul,ha]

theorem square_zero (hd : (J^2).natDegree ≤ r)
    (h₁ : barR (J.eval 1) = 0) (h₀ : barR (J.eval 0) = 0)
    (he : raw r (J^2) = -(a^2)) : J.map barR = 0 := by
  have ha := raw_bar hd
  rw [he] at ha
  simp only [map_neg,map_pow,eval_pow,map_sub,h₁,h₀,zero_pow (by decide : 2 ≠ 0),
    sub_self,mul_zero,neg_eq_zero] at ha
  have hz : barR a = 0 := sq_eq_zero_iff.mp ha
  apply sq_eq_zero_iff.mp
  rw [← Polynomial.map_pow]
  ext i : 2
  rw [coeff_map,coeff_zero]
  by_cases h : i ≤ r
  · rcases Nat.eq_zero_or_pos i with e|e
    · rw [e,coeff_zero_eq_eval_zero,eval_pow,map_pow,h₀]; simp
    have h' := raw_derivative hd e h
    rw [he,map_neg,map_neg,square_vanish hz,map_sub,map_sub,eval_pow,eval_pow,
      square_vanish h₁,square_vanish h₀] at h'
    simpa using h'.symm
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.mp h)),map_zero]

theorem bar_contradiction {x y : RTree} (ho : x.order = y.order)
    (hd : ((x.D-y.D)^2).natDegree ≤ r)
    (he : raw r ((x.D-y.D)^2) = -(a^2)) : x = y := by
  apply barred_injective
  change x.D.map barR = y.D.map barR
  rw [← sub_eq_zero,← Polynomial.map_sub]
  refine square_zero hd ?_ ?_ he
  · rw [eval_sub,map_sub,← eval_map_apply,← eval_map_apply,map_one]
    exact sub_eq_zero.mpr ((barred_values x).1.trans (by rw [ho]; exact (barred_values y).1.symm))
  rw [eval_sub,map_sub,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
    D_eq,D_eq,coeff_add,coeff_add,core_zero,core_zero,zero_add,zero_add,coeff_C_zero,coeff_C_zero,
    same_bar_U ho,sub_self]

theorem cut_raw (hd : F.natDegree < r) (hl : F.map (cut (r-1)).toRingHom = F) :
    cut (r-1) (raw r F) = raw r F := by
  have hh (k : ℕ) : cut (r-1) (F.coeff k) = F.coeff k :=
    (coeff_map _ _).symm.trans (congrArg (fun f : R[X] => f.coeff k) hl)
  rw [raw,map_sub,map_sum,hh]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : i < r
  · rw [map_mul,hh,cut_p (Finset.mem_Ico.mp hi).1 (by omega)]
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_le (not_lt.mp he)),mul_zero,map_zero]

theorem lift_square {π : R →+* E} (hi : Independent π r)
    {x y : RTree} (ho : x.order = y.order) (hb : 2*x.order < r)
    (ha : cut (r-1) a = a)
    (he : L r (π ∘ p) ((x.D.map π-y.D.map π)^2) = -(π a)^2) : x = y := by
  have hd : ((x.D-y.D)^2).natDegree < r := by
    apply natDegree_pow_le.trans_lt
    have := natDegree_sub_le x.D y.D
    rw [D_degree,D_degree,← ho,max_self] at this
    omega
  apply bar_contradiction ho hd.le (a := a)
  apply hi (r-1) (by omega)
  · apply cut_raw hd
    rw [Polynomial.map_pow,Polynomial.map_sub,
      cut_tree (by omega : x.order ≤ r-1),cut_tree (by omega : y.order ≤ r-1)]
  · rw [map_neg,map_pow,ha]
  · rw [raw_map,Polynomial.map_pow,Polynomial.map_sub,map_neg,map_pow,he]

end StanleyM3.HFT.Eliminate
