module
public import StanleyM3.Pairing.OriginalLayer

/-! The pure z^N term and the x z^(N-1) term. These are the only two
coefficients used for the forced earlier position. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}


theorem Gamma.present_entries (g : Gamma a m s k l h u) (hx : x ∈ l+h)
    (hp : Present x k) :
    pairCoeff a m k l h 0 = signedTop m k l h ∧
    pairCoeff a m k l h 1 = -signedTop m k l h := by
  have he := g.pair_poly hx (X-1) (fun z => ⟨z-1,by simp [scalar]⟩)
  have hm := g.three
  rw [bit,ite_eq_left hp,scalar,map_one,map_one,one_mul,
    show (-1:R[X])-(X-1) = -X by ring,show (1:R[X])+(X-1) = X by ring] at he
  have h0 := congrArg (fun q : R[X] => q.coeff 0) he
  rw [shifted_hom _ (by omega) (by omega),shifted_pow_zero,coeff_X_mul_zero,zero_mul,sub_zero,
    coeff_mul_C,coeff_sub,coeff_X_pow,ite_eq_right (by omega),shifted_pow_zero,zero_sub,
    show (-1:R)^m = (-1)^(m-1)*(-1) by rw [← pow_succ,Nat.sub_add_cancel (by omega)],
    mul_neg_one,neg_neg] at h0
  have hz := mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h0
  refine ⟨hz,?_⟩
  have h1 := congrArg (fun q : R[X] => q.coeff 1) he
  rw [shifted_hom _ (by omega) (by omega),shifted_pow_one,hz,
    show (X*(X-1)^(m-1-1):R[X]).coeff 1 = ((X-1)^(m-1-1):R[X]).coeff 0 from coeff_X_mul ..,
    shifted_pow_zero,coeff_mul_C,coeff_sub,coeff_X_pow,ite_eq_right (by omega),zero_sub,
    shifted_pow_one,show (-1:R)^(m-1) = (-1)^(m-1-1)*(-1) by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)],Nat.cast_sub (by omega),Nat.cast_one] at h1
  apply mul_left_cancel₀ (pow_ne_zero (m-1-1) (neg_ne_zero.mpr (one_ne_zero : (1:R) ≠ 0)))
  linear_combination -h1

theorem Gamma.absent_entries (g : Gamma a m s k l h u) (hx : x ∈ l+h)
    (ha : ¬ Present x k) :
    pairCoeff a m k l h 0 = (m:R)*signedTop m k l h ∧
    pairCoeff a m k l h 1 = -((m.choose 2:R)*signedTop m k l h) := by
  have hm := g.three
  have h₀ := g.absent_entry hx ha (i := 0) (by omega)
  have h₁ := g.absent_entry hx ha (i := 1) (by omega)
  constructor
  · simpa using h₀
  · rw [pow_one,neg_one_mul,neg_eq_iff_eq_neg] at h₁
    exact h₁

theorem pair_zero (a m k : ℕ) (l h : Multiset RTree) :
    pairCoeff a m k l h 0 = layer (pd (a-k) (m-1) (bigDelta l h)) (m*k) := by
  rw [pairCoeff,polar_part,mix,pd_zero,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,one_mul]

theorem pair_one (a m k : ℕ) (l h : Multiset RTree) :
    pairCoeff a m k l h 1 = ((m-1):ℕ) • layer
      (MvPolynomial.pderiv a (pd (a-k) (m-1-1) (bigDelta l h))) (m*k) := by
  rw [pairCoeff,polar_part,show (m-1).choose 1 = m-1 by simp,mix_succ a _ 0,
    mix,pd_zero,nsmul_eq_mul]

namespace Unmatched
variable (w : Unmatched a m s k l h u)
include w

theorem signed_ne : signedTop m k l h ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) w.nonzero

theorem pure_nonzero : pairCoeff a m k l h 0 ≠ 0 := by
  obtain ⟨y,hy⟩ := w.exists_left
  have hy' : y ∈ l+h := Multiset.mem_add.mpr (.inl hy)
  by_cases hp : Present y k
  · rw [(w.present_entries hy' hp).1]; exact w.signed_ne
  rw [(w.absent_entries hy' hp).1]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by have := w.three; omega)) w.signed_ne

theorem smaller_lt : s < k := by
  by_contra! hk
  have ht := (agree_sub.mpr w.original).iter (a-k) (m-1)
  rw [pd_zero_poly] at ht
  apply w.pure_nonzero
  rw [pair_zero]
  apply layers_agree ht
  have hm : m*k = (m-1)*k+k := by
    have := w.three
    rw [← Nat.succ_mul,show (m-1).succ = m by omega]
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left (m-1) (show k ≤ a by have := w.short; omega)
  omega

end Unmatched
end StanleyM3.Pairing

