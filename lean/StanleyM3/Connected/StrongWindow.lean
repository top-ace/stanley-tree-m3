module
public import StanleyM3.Connected.Translate

/-! At positive mark scale a low completion contributes an additional
power of ξ. The recurrence then eliminates all original weights w with
ja+w+r ≤ ma+s from the first possible marked layer. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
open MvPolynomial (pderiv)
variable {a m s r e b k i j : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {F E : R}

theorem Flat.completion (h : Flat r e k F) (he : 0 < e) (i : ℕ) :
    Flat r e (k+1) (lowComplete r i F) := by
  apply Flat.sum
  intro t _
  rw [mul_comm]
  apply (h.layer t).raise he
  rw [xi_zero,cut_const,p,MvPolynomial.constantCoeff_X,map_zero]

theorem earlier_product (hh : ∀ n < i, Flat r e k (layer F n)) (E : R) :
    Flat r e k (layer (E*F) i - layer E 0 * layer F i) := by
  have he : layer (E*F) i =
      ∑ z ∈ Finset.antidiagonal i, layer E z.1 * layer F z.2 := by
    rw [layer,map_mul,coeff_mul]; rfl
  rw [he,← Finset.add_sum_erase _ _ (show (0,i) ∈ Finset.antidiagonal i by simp),
    add_sub_cancel_left]
  apply Flat.sum
  rintro ⟨c,d⟩ hd
  simp only [Finset.mem_erase,ne_eq,Prod.mk.injEq,Finset.mem_antidiagonal] at hd
  exact (hh d (by omega)).left _

theorem kill_marked (h : Flat r e k F) (he : 0 < e)
    (hh : ∀ n < i, Flat r e (k+1) (layer F n))
    (hE : 0 ≤ MvPolynomial.constantCoeff (layer E 0))
    (hp : Flat r e (k+1) (j • layer (E*F) i + layer F i)) :
    Flat r e (k+1) (layer F i) := by
  let A := (j:R)*layer E 0 + 1
  have ha : (xi A).coeff 0 ≠ 0 := by
    rw [xi_zero,show A = _ from rfl,map_add,map_mul,map_natCast,map_one]
    exact C_ne_zero.mpr (add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg j) hE) zero_lt_one).ne'
  apply (h.layer i).cancel he ha
  have ht := hp.sub ((earlier_product hh E).smul j)
  convert ht using 1
  simp only [A,nsmul_eq_mul]
  ring

namespace Trial
variable (w : Trial a m s r e l h u v x)
include w

theorem row_strengthen (hi : j*a+i+r ≤ m*a+s) :
    Flat r e (rowOrder x h+1) (layer (row r a l h u v j) i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases low : j*a+i ≤ (m-1)*a+s
    · rw [w.pair.row_low low]
      exact Flat.zero _ _ _
    have hm : m*a = (m-1)*a+a := by
      have := w.pair.three
      exact (congrArg (· * a) (show m=m-1+1 by omega)).trans (Nat.succ_mul ..)
    let b := m*a+s+1-(j*a+i)
    have hr : r < b := by unfold b; omega
    have hb : b ≤ a := by unfold b; omega
    have hh := w.prepared.rec1 w.pair (j := j) (i := i) w.member hr hb
      (by unfold b; omega)
    apply kill_marked (j := j) (w.row_flat _) w.positive
      (fun n hn => ih n hn (by omega)) (nonneg_mark x b r)
    rw [eq_neg_of_add_eq_zero_left hh]
    exact ((((w.row_flat (j+1)).left _).completion w.positive i).smul _).neg

theorem strict_window (hb : b ≤ 2)
    (hn : (Lmark a r e b (rowOrder x h) l h u v j).coeff i ≠ 0) :
    m*a+s < j*a+(i+b*r)+r := by
  by_contra! hi
  have hz := (w.row_strengthen hi).coeff_zero hb
  have ht := J_layer r e b (i+b*r) (rowOrder x h) i (row r a l h u v j)
  rw [hz,coeff_zero,ite_eq_left rfl,w.row_value hb] at ht
  exact hn ht.symm

end Trial
end StanleyM3.Connected

