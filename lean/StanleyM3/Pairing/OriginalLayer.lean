module
public import StanleyM3.Pairing.LabelPencil

/-! Original coordinates of the degree-(m-1) first layer. The argument
uses one univariate identity and keeps the factorial for the ordered
derivatives. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset

def pairCoeff (a m k : ℕ) (l h : Multiset RTree) :=
  polar (part a) (part (a-k)) (m-1) (m*k) (bigDelta l h)

def signedTop (m k : ℕ) (l h : Multiset RTree) :=
  ((m-1).factorial:R) * labelDelta k l h

theorem Gamma.pair_poly (g : Gamma a m s k l h u) (hx : x ∈ l+h)
    (Z : R[X]) (hz : ∀ z : ℚ, ∃ t, Z.eval (scalar z) = scalar t) :
    homPoly (m-1) (pairCoeff a m k l h) (-1-C (scalar (bit x k))*Z) Z =
      ((1+Z)^m-Z^m)*C (signedTop m k l h) := by
  apply scalar_ext
  intro z
  obtain ⟨t,ht⟩ := hz z
  have hs : scalar (-1-bit x k*t) = -1-scalar (bit x k)*scalar t := by
    simp [scalar]
  rw [homPoly_eval,eval_sub,eval_neg,eval_one,eval_mul,eval_C,ht,← hs,
    eval_mul,eval_sub,eval_pow,eval_add,eval_one,eval_pow,eval_C,ht,pairCoeff,
    polar_T (f := fun _ => 1) (g := slope (a-k)) g.toPair g.basic.top
      (g.basic.free (j := k) le_rfl (.inr rfl)) (fun y hy => top_deriv (g.maximal y hy))
      (fun _ _ => rfl),g.raw_next hx,signedTop]
  ring

theorem hom_neg_coeff (f : ℕ → R) (hi : i ≤ n) :
    (homPoly n f (-1) X).coeff (n-i) = (-1)^i*f i := by
  have h (j : ℕ) : (-1:R[X])^j * X^(n-j) * C (f j) =
      C ((-1)^j * f j) * X^(n-j) := by
    rw [map_mul,map_pow,map_neg,map_one]; ring
  rw [homPoly,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (by omega)),
    h,coeff_C_mul_X_pow,ite_eq_left rfl]
  intro j hj hne
  have := mem_range.mp hj
  rw [h,coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem Gamma.absent_entry (g : Gamma a m s k l h u) (hx : x ∈ l+h)
    (ha : ¬ Present x k) (hi : i < m) :
    (-1)^i * pairCoeff a m k l h i = (m.choose (i+1):R) * signedTop m k l h := by
  have he := g.pair_poly hx X (fun z => ⟨z,eval_X⟩)
  rw [bit,ite_eq_right ha,scalar,map_zero,map_zero,zero_mul,sub_zero,add_comm (1:R[X])] at he
  rw [← hom_neg_coeff _ (by omega : i ≤ m-1),he,coeff_mul_C,coeff_sub,coeff_X_add_one_pow,
    coeff_X_pow,ite_eq_right (by omega),sub_zero,Nat.sub_sub,
    Nat.add_comm 1,Nat.choose_symm hi]

theorem shifted_pow_zero (n : ℕ) : ((X-1:R[X])^n).coeff 0 = (-1)^n := by
  rw [coeff_zero_eq_eval_zero,eval_pow,eval_sub,eval_X,eval_one,zero_sub]

theorem shifted_pow_one (n : ℕ) : ((X-1:R[X])^n).coeff 1 = n*(-1)^(n-1) := by
  rw [show (X-1:R[X]) = X + C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow]
  simp [mul_comm]

theorem shifted_hom (f : ℕ → R) (hn : 0 < n) (hi : i ≤ 1) :
    (homPoly n f (-X) (X-1)).coeff i =
      ((X-1)^n : R[X]).coeff i * f 0 - (X*(X-1)^(n-1) : R[X]).coeff i * f 1 := by
  rw [homPoly,finsetSum_coeff,
    ← add_sum_erase _ _ (show 0 ∈ range (n+1) by simp),sum_eq_single_of_mem 1 (by simp;omega)]
  · rw [pow_zero,one_mul,Nat.sub_zero,coeff_mul_C,pow_one,
      show (-X:R[X]) * (X-1)^(n-1) = -(X*(X-1)^(n-1)) by ring,
      coeff_mul_C,coeff_neg,neg_mul]
    ring
  intro j hj hne
  have hj' := (mem_erase.mp hj).1
  have hd : (X:R[X])^j ∣ (-X)^j * (X-1)^(n-j) * C (f j) := by
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    have h : (X:R[X]) ∣ (-X:R[X]) := ⟨-1,by ring⟩
    exact pow_dvd_pow_of_dvd h j
  exact X_pow_dvd_iff.mp hd _ (by omega)

end StanleyM3.Pairing

