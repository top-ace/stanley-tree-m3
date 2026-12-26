module
public import StanleyM3.Obstruction.TwoDegrees

/-! Coefficient comparisons after evaluation, including the exclusion of
the free mark from the leading diagonal coefficient J. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] {w : Window} {W d n : ℕ} {S T : K[X]}

def eulerPart (n : ℕ) (S T : K[X]) : K[X] :=
  T + ((n+2:ℕ):K[X]) * S - (X-1) * derivative S

theorem eulerPart_top (n : ℕ) (T : K[X]) (hd : S.natDegree ≤ d) :
    (eulerPart n S T).coeff d = T.coeff d + (((n+2:ℕ):K)-d) * S.coeff d := by
  rw [eulerPart,coeff_sub,coeff_add,coeff_natCast_mul,sub_mul,one_mul,coeff_sub,
    coeff_derivative,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_succ_self _)),
    zero_mul,sub_zero]
  cases d with
  | zero => rw [coeff_X_mul_zero,Nat.cast_zero,sub_zero,sub_zero]
  | succ i =>
    rw [coeff_X_mul,coeff_derivative]
    push_cast
    ring

theorem Book.low_coeff_zero (h : Book w W S T) (hs : W ≤ w.s) (hd : 0 < d)
    (hd' : d < w.n+2) : S.coeff d = 0 := by
  obtain ⟨c,hc,_⟩ := h.low hs
  rw [hc,Window.weightBit]
  split
  · rw [coeff_C_mul_X_pow,ite_eq_right hd'.ne]
  rw [one_pow,mul_one,coeff_C,ite_eq_right hd.ne']

/-- When the nonfree weight is less than a+k, the degree-(N−1) part
has no z term before evaluating x. With ε=1 we additionally require
the strict bound W<a, forcing that part to vanish altogether. -/
theorem Book.lower_linear_zero (h : Book w W S T) (hs : w.s < W)
    (hw : W ≤ w.a+w.k) (hw' : w.ε = true → W ≤ w.a) :
    (eulerPart w.n S T).coeff 1 = 0 := by
  have ha : W < 2*w.a := by have := w.kr; have := w.ra; omega
  obtain ⟨L,H,hL,_,hS,hT⟩ := h.reduce hs ha
  rw [eulerPart,← euler hS hT,piece,finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  by_cases hz : L i = 0
  · simp [term,hz]
  have he := (hL i (Nat.le_of_lt_succ (mem_range.mp hi)) hz).lower
  have hi' : i = 0 := by
    by_contra! hh
    have hk : w.k ≤ w.k*i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hh)
    omega
  have hε : w.ε = false := Bool.eq_false_iff.mpr fun h => by have := hw' h; omega
  rw [hi',term,x₀,ite_eq_right (by simp [hε]),pow_zero,mul_one,
    show (-1 : K[X]) = C (-1) by simp,← map_pow,← map_mul,coeff_C,ite_eq_right (by decide)]

variable [CharZero K]

/-- At a coefficient supported in the linear-in-z part of J, take U^N.
The displayed derivative relation and the support of the lower degree
force the linear coefficient to vanish. -/
theorem no_linear_mark (hp : Packing w) (h : Book w W S T) (hw : W ≤ w.k+w.r*(w.n+2))
    (hd : S.natDegree ≤ 1)
    (ht : T.coeff 1 = -(((w.n+1:ℕ):K)/2) * S.coeff 1) : S.coeff 1 = 0 := by
  rcases le_or_gt W w.s with hs|hs
  · exact h.low_coeff_zero hs (by decide) (by omega)
  have hz := h.lower_linear_zero hs (by have := hp.total; omega)
    (fun he => by have := hp.inside he; have := w.ra; omega)
  rw [eulerPart_top _ _ hd,ht] at hz
  have hne : ((w.n+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply (mul_eq_zero.mp (show ((w.n+1:ℕ):K) * S.coeff 1 = 0 from ?_)).resolve_left hne
  push_cast at hz ⊢
  linear_combination 2 * hz

theorem independent_of_mark (hp : Packing w) (h : Book w W S T) (hw : W ≤ w.k+w.r*(w.n+2))
    (hd : S.natDegree ≤ 1) {c : K}
    (ht : T = C c - C (((w.n+1:ℕ):K)/2) * S) : S = C (S.coeff 0) := by
  have he : S.coeff 1 = 0 := by
    apply no_linear_mark hp h hw hd
    rw [ht,coeff_sub,coeff_C,ite_eq_right (by decide),zero_sub,coeff_C_mul,neg_mul]
  ext j
  rcases j with _|_|j
  · rw [coeff_C_zero]
  · simp [he]
  rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_C,ite_eq_right (by omega)]

end StanleyM3.Obstruction
