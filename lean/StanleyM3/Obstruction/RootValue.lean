module
public import StanleyM3.Obstruction.Bounds
public import StanleyM3.Obstruction.Vanish

/-! Evaluation and its x derivative at the genuine order-zero root,
as polynomials in y with all nonfree labels independent. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
open MvPolynomial (pderiv)
variable {w : Window} {ν : Exp} {F T D : R} {m d i : ℕ}

abbrev Result := MvPolynomial ℕ ℚ[X]

def rootMap (w : Window) : R →ₐ[ℚ] Result :=
  projectPair w.a (w.a-w.k) (x₀ w.ε) (X-1)

theorem root_select (w : Window) (ν : Exp) (T : R) (d : ℕ) :
    select w.a (w.a-w.k) (x₀ w.ε) (X-1 : ℚ[X]) ν T d = piece w.ε d (pick w ν T d) := by
  rfl

theorem MarkBound.value (ht : MarkBound w m T) (hν : clean w ν) :
    (rootMap w T).coeff ν = ∑ d ∈ range (m+1), piece w.ε d (pick w ν T d) := by
  rw [rootMap,projectPair_coeff w.diff hν _ _ T m (fun _ _ he => ht.tag hν he)]
  exact sum_congr rfl fun d _ => root_select w ν T d

theorem pick_pderiv (hν : clean w ν) (T : R) (hi : i ≤ d) :
    pick w ν (pderiv w.a T) d i = pick w ν T (d+1) i * ((d+1-i:ℕ):ℚ) := by
  have he : marked w ν (d+1) i = marked w ν d i + Finsupp.single w.a 1 := by
    rw [marked,marked,show d+1-i=d-i+1 by omega,Finsupp.single_add]
    ac_rfl
  rw [pick,pick,MvPolynomial.coeff_pderiv,marked_x hν,he,
    show d+1-i=d-i+1 by omega,Nat.cast_add,Nat.cast_one]

theorem piece_pderiv (hν : clean w ν) (T : R) (d : ℕ) :
    piece w.ε d (pick w ν (pderiv w.a T) d) = pieceDx w.ε (d+1) (pick w ν T (d+1)) := by
  rw [piece,pieceDx,sum_range_succ _ (d+1)]
  have hz (a : ℚ) : termDx w.ε (d+1) (d+1) a = 0 := by simp [termDx]
  rw [hz,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [term,termDx,pick_pderiv hν T h,map_mul,map_natCast,show d+1-i-1=d-i by omega]

theorem MarkBound.derivative (ht : MarkBound w (m+1) T) (hν : clean w ν) :
    (rootMap w (MvPolynomial.pderiv w.a T)).coeff ν =
      ∑ d ∈ range (m+1+1), pieceDx w.ε d (pick w ν T d) := by
  rw [ht.pderiv.value hν,sum_range_succ' _ (m+1)]
  have hz : pieceDx w.ε 0 (pick w ν T 0) = 0 := by simp [pieceDx,termDx]
  rw [hz,add_zero]
  exact sum_congr rfl fun d _ => piece_pderiv hν T d

theorem axis_degree (ε : Bool) : (x₀ ε : ℚ[X]).natDegree ≤ 1 := by
  cases ε <;> simp [x₀]

theorem piece_degree (ε : Bool) (d : ℕ) (a : ℕ → ℚ) :
    (piece ε d a).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hd := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold term
  refine natDegree_mul_le.trans
    ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans
      (natDegree_pow_le_of_le (d-i) (axis_degree ε))) natDegree_pow_le).trans ?_)
  rw [← C_1,natDegree_X_sub_C]
  simpa using (Nat.sub_add_cancel hd).le

theorem piece_final {A : ℕ → ℚ} (hA : ∀ i < d, A i = 0) (ε : Bool) :
    (piece ε d A).coeff d = A d := by
  rw [piece,sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [term,Nat.sub_self,pow_zero,mul_one,coeff_C_mul,sub_eq_add_neg,
      ← C_1,← map_neg,coeff_X_add_C_pow,Nat.sub_self,pow_zero,Nat.choose_self,
      Nat.cast_one,one_mul,mul_one]
  intro i hi hne
  rw [term,hA i (by have := mem_range.mp hi; omega),map_zero,zero_mul,zero_mul]

/-- If W > Nk, the weight ceiling ma leaves only z^m as a possible
degree-m term. A degree bound on S therefore erases the entire top. -/
theorem no_top (ht : MarkBound w (w.n+3) T) (hν : clean w ν)
    (hwt : (wt T).natDegree ≤ w.a*(w.n+3)) (hw : w.k*(w.n+2) < orig ν)
    (hs : ((rootMap w T).coeff ν).natDegree ≤ w.n+2) : NoTop w ν T := by
  have ha (i : ℕ) (hi : i < w.n+3) : pick w ν T (w.n+3) i = 0 := by
    by_contra hn
    have hh := coeff_weight_le hwt (show T.coeff (marked w ν (w.n+3) i) ≠ 0 from hn)
    have he := marked_weight w ν hi.le
    have := Nat.mul_le_mul_left w.k (show i ≤ w.n+2 by omega)
    omega
  intro i hi
  rcases hi.eq_or_lt with rfl|he
  · have hz := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (Nat.lt_succ_self _))
    rw [ht.value hν,sum_range_succ,coeff_add,piece_final ha] at hz
    have hd := natDegree_sum_le_of_forall_le (range (w.n+3))
      (fun j => piece w.ε j (pick w ν T j)) (n := w.n+2)
      (fun j hj => (piece_degree ..).trans (Nat.le_of_lt_succ (mem_range.mp hj)))
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_succ_self _)),zero_add] at hz
    exact hz
  exact ha i he

theorem Equation.root_book (h : Equation w F T D) (hν : clean w ν)
    (ht : MarkBound w (w.n+3) T) (hwt : (wt T).natDegree ≤ w.a*(w.n+3))
    (hw : w.k*(w.n+2) < orig ν)
    (hs : ((rootMap w T).coeff ν).natDegree ≤ w.n+2) :
    Book w (orig ν) ((rootMap w T).coeff ν) ((rootMap w (pderiv w.a T)).coeff ν) := by
  have hz := no_top ht hν hwt hw hs
  have hk := (Nat.le_mul_of_pos_right w.k (show 0 < w.n+2 by omega)).trans hw.le
  have he := h.book hν hk hz
  rw [ht.value hν,ht.derivative hν,sum_range_succ,piece_zero hz,add_zero,
    sum_range_succ _ (w.n+3),pieceDx_zero hz,add_zero]
  exact he

end StanleyM3.Obstruction
