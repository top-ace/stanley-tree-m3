module
public import StanleyM3.Obstruction.Diagonal

/-! Finite-order product expansions in the cost variable. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset

variable {A : Type} [CommRing A] {ι : Type} [DecidableEq ι]
variable {F G : A[X]} {n e j : ℕ} {u : ι → A[X]} {s : Finset ι} {L : A}

def skipCost (n : ℕ) (F : A[X]) : A[X] := divX^[n] F

theorem skipCost_coeff (n j : ℕ) (F : A[X]) : (skipCost n F).coeff j = F.coeff (n+j) := by
  induction n generalizing j with
  | zero => simp [skipCost]
  | succ n ih =>
    rw [skipCost,Function.iterate_succ_apply',coeff_divX,← skipCost,ih,show n+(j+1) = n+1+j by omega]

theorem skipCost_restore (hf : X^n ∣ F) : X^n * skipCost n F = F := by
  obtain ⟨G,rfl⟩ := hf
  congr 1
  ext j
  rw [skipCost_coeff,Nat.add_comm n j,coeff_X_pow_mul]

theorem mul_0 (F G : A[X]) :
    (F*G).coeff 0 = F.coeff 0 * G.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_mul]

theorem mul_1 (F G : A[X]) :
    (F*G).coeff 1 = F.coeff 0 * G.coeff 1 + F.coeff 1 * G.coeff 0 := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * G.coeff j)]
  simp [sum_range_succ]

theorem mul_2 (F G : A[X]) :
    (F*G).coeff 2 = F.coeff 0 * G.coeff 2 + F.coeff 1 * G.coeff 1 +
      F.coeff 2 * G.coeff 0 := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * G.coeff j)]
  simp [sum_range_succ]

theorem mul_3 (F G : A[X]) :
    (F*G).coeff 3 = F.coeff 0 * G.coeff 3 + F.coeff 1 * G.coeff 2 +
      F.coeff 2 * G.coeff 1 + F.coeff 3 * G.coeff 0 := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * G.coeff j)]
  simp [sum_range_succ]

omit [DecidableEq ι] in
theorem product_0 (s : Finset ι) (u : ι → A[X]) :
    (∏ i ∈ s, u i).coeff 0 = ∏ i ∈ s, (u i).coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_prod]

theorem product_1 (s : Finset ι) (u : ι → A[X]) :
    (∏ i ∈ s, u i).coeff 1 =
      ∑ i ∈ s, (u i).coeff 1 * ∏ j ∈ s.erase i, (u j).coeff 0 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,mul_1,ih,product_0,sum_insert hi,erase_insert hi,add_comm,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have he : j ≠ i := by rintro rfl; contradiction
    rw [erase_insert_of_ne he.symm,prod_insert (by simp [hi])]
    ring

theorem product_gap (hg : ∀ i ∈ s, (u i).coeff 1 = 0) :
    (∏ i ∈ s, u i).coeff 1 = 0 := by
  rw [product_1]
  exact sum_eq_zero fun i hi => by rw [hg i hi,zero_mul]

theorem product_next (hh : 0 < j) (hj : j = 1 ∨ j ≤ 3 ∧ ∀ i ∈ s, (u i).coeff 1 = 0)
    (hz : ∀ i ∈ s, (u i).coeff 0 = L) :
    (∏ i ∈ s, u i).coeff j = L^(s.card-1) * ∑ i ∈ s, (u i).coeff j := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one,hh.ne']
  | @insert i s hi ih =>
    have hj' : j = 1 ∨ j ≤ 3 ∧ ∀ t ∈ s, (u t).coeff 1 = 0 :=
      hj.imp_right fun h => ⟨h.1,fun t ht => h.2 _ (mem_insert_of_mem ht)⟩
    have hz' (t) (ht : t ∈ s) := hz t (mem_insert_of_mem ht)
    have h₀ : (∏ t ∈ s, u t).coeff 0 = L^s.card := by
      rw [product_0,prod_congr rfl hz',prod_const]
    have h : (u i * ∏ t ∈ s, u t).coeff j =
        (u i).coeff 0 * (∏ t ∈ s, u t).coeff j + (u i).coeff j * (∏ t ∈ s, u t).coeff 0 := by
      rcases hj with rfl|⟨h,hg⟩
      · exact mul_1 ..
      have hi' := hg i (mem_insert_self ..)
      have hg' := product_gap (u := u) (s := s) (fun t ht => hg _ (mem_insert_of_mem ht))
      have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl|rfl|rfl
      · exact mul_1 ..
      · rw [mul_2,hi',zero_mul,add_zero]
      rw [mul_3,hi',hg',zero_mul,mul_zero,add_zero,add_zero]
    rw [prod_insert hi,h,hz _ (mem_insert_self ..),h₀,ih hj' hz',sum_insert hi,
      card_insert_of_notMem hi,Nat.add_sub_cancel]
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp [mul_comm]
    have he := Nat.sub_add_cancel (card_pos.mpr hs)
    rw [← mul_assoc,← pow_succ',he]
    ring


open HighCol (At diff diff_eq eval_same_zero)
variable {P : R[X][X]} {U V : R[X]} {b : R}

theorem divided_const (P : R[X][X]) (hu : U.coeff 0 = b) (hv : V.coeff 0 = b) :
    (diff P U V).coeff 0 = ((derivative P).eval (C b)).coeff 0 := by
  have he := congrArg (fun W : R[X][X] => (derivative W).eval V) (diff_eq P V)
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,eval_add,eval_mul,
    eval_sub,eval_X,eval_C,sub_self,one_mul,zero_mul,add_zero] at he
  unfold diff
  rw [eval_same_zero _ (hu.trans hv.symm),he]
  exact eval_same_zero _ (hv.trans coeff_C_zero.symm)

theorem eval_increment (hd : C (X^n) ∣ P) (hu : U.coeff 0 = b) (hv : V.coeff 0 = b)
    (hh : X^e ∣ U-V) :
    At (P.eval U - P.eval V) (n+e)
      ((U.coeff e - V.coeff e) * ((derivative P).eval (C b)).coeff n) := by
  obtain ⟨Q,rfl⟩ := hd
  have he := congrArg (eval U) (diff_eq Q V)
  rw [eval_mul,eval_sub,eval_X,eval_C,eval_sub,eval_C] at he
  have ha : At (U-V) e (U.coeff e - V.coeff e) := ⟨hh,coeff_sub ..⟩
  have hb : At (diff Q U V) 0 (((derivative Q).eval (C b)).coeff 0) :=
    ⟨by simp,divided_const _ hu hv⟩
  have hc := ha.mul hb
  rw [Nat.add_zero,diff,he] at hc
  have hx : At (X^n) n (1:R) := ⟨dvd_refl _,by simp⟩
  rw [eval_mul,eval_mul,eval_C,eval_C,← mul_sub,derivative_mul,derivative_C,zero_mul,zero_add,
    eval_mul,eval_C,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]
  simpa only [one_mul] using hx.mul hc


end StanleyM3.Obstruction
