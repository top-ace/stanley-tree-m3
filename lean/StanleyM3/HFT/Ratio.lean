module
public import StanleyM3.HFT.LinearTerms
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

variable {N Q N' Q' : R[X]}

def LowPoly (j : ℕ) (P : R[X]) := P.map (cut (j-1)).toRingHom = P

theorem LowPoly.add (h : LowPoly j N) (h' : LowPoly j N') : LowPoly j (N+N') := by
  unfold LowPoly at *
  rw [Polynomial.map_add,h,h']

theorem LowPoly.sub (h : LowPoly j N) (h' : LowPoly j N') : LowPoly j (N-N') := by
  unfold LowPoly at *
  rw [Polynomial.map_sub,h,h']

theorem LowPoly.mul (h : LowPoly j N) (h' : LowPoly j N') : LowPoly j (N*N') := by
  unfold LowPoly at *
  rw [Polynomial.map_mul,h,h']

theorem LowPoly.coeff (h : LowPoly j N) (i : ℕ) : cut (j-1) (N.coeff i) = N.coeff i := by
  have e := congrArg (fun z : R[X] => z.coeff i) h
  rw [coeff_map] at e
  exact e

/-- The first variation at all p_i = 0 is supported strictly above
the degree of the denominator and its evaluation at T=1 is positive. -/
structure Gap (N Q : R[X]) : Prop where
  num : N.map aug = 0
  den : Q.map aug = X^Q.natDegree
  pos : 0 < (lin N).eval 1
  low : ∀ i ≤ Q.natDegree, (lin N).coeff i = 0

theorem Gap.add (h : Gap N Q) (h' : Gap N' Q') (hq : Q ≠ 0) (hq' : Q' ≠ 0) :
    Gap (N*Q'+N'*Q) (Q*Q') := by
  have e : lin (N*Q'+N'*Q) = lin N * X^Q'.natDegree + lin N' * X^Q.natDegree := by
    rw [lin_add,lin_mul,lin_mul,h.num,h'.num,h.den,h'.den,zero_mul,zero_mul,zero_add,zero_add]
  constructor
  · rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,h.num,h'.num,
      zero_mul,zero_mul,add_zero]
  · rw [Polynomial.map_mul,h.den,h'.den,natDegree_mul hq hq',pow_add]
  · rw [e]
    simpa using add_pos h.pos h'.pos
  · intro i hi
    rw [natDegree_mul hq hq'] at hi
    rw [e,coeff_add,coeff_mul_X_pow',coeff_mul_X_pow',h.low _ (by omega),h'.low _ (by omega)]
    simp

theorem Gap.degree (h : Gap N Q) : Q.natDegree < N.natDegree := by
  by_contra! he
  have e : lin N = 0 := by
    ext i
    rw [coeff_zero]
    rcases le_or_gt i Q.natDegree with hi|hi
    · exact h.low i hi
    · exact coeff_eq_zero_of_natDegree_lt ((degree_lin N).trans_lt (he.trans_lt hi))
  have hp := h.pos
  simp [e] at hp

/-- N/Q is a sum of one or more partner expressions. k counts the
summands with leading term -T^j. Their signs cannot cancel. -/
structure Ratio (j : ℕ) (N Q : R[X]) : Prop where
  num : LowPoly j N
  den : LowPoly j Q
  nz : Q ≠ 0
  bound : N.natDegree ≤ j + Q.natDegree
  leading : ∃ k : ℕ, N.coeff (j+Q.natDegree) = -(k : R)*Q.leadingCoeff ∧
    (k = 0 → Gap N Q)

theorem mul_coeff_bound {a : ℕ} (h : N.natDegree ≤ a) (Q : R[X]) :
    (N*Q).coeff (a + Q.natDegree) = N.coeff a * Q.leadingCoeff := by
  rcases h.eq_or_lt with e|e
  · subst a; exact coeff_mul_degree_add_degree _ _
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
        (Nat.add_lt_add_right e _)),coeff_eq_zero_of_natDegree_lt e,zero_mul]

theorem Ratio.add (h : Ratio j N Q) (h' : Ratio j N' Q') :
    Ratio j (N*Q'+N'*Q) (Q*Q') := by
  refine ⟨(h.num.mul h'.den).add (h'.num.mul h.den),h.den.mul h'.den,
    mul_ne_zero h.nz h'.nz,?_,?_⟩
  · apply (natDegree_add_le _ _).trans
    rw [natDegree_mul h.nz h'.nz]
    have := h.bound
    have := h'.bound
    apply max_le <;> apply natDegree_mul_le.trans <;> omega
  · obtain ⟨k,hk,hg⟩ := h.leading
    obtain ⟨l,hl,hg'⟩ := h'.leading
    refine ⟨k+l,?_,fun he => (hg (by omega)).add (hg' (by omega)) h.nz h'.nz⟩
    rw [coeff_add,natDegree_mul h.nz h'.nz,← add_assoc,mul_coeff_bound h.bound,hk,
      show j+Q.natDegree+Q'.natDegree = j+Q'.natDegree+Q.natDegree by omega,
      mul_coeff_bound h'.bound,hl,leadingCoeff_mul,Nat.cast_add]
    ring

theorem Ratio.degree (h : Ratio j N Q) (hj : 0 < j) :
    Q.natDegree < N.natDegree := by
  obtain ⟨k,hk,hg⟩ := h.leading
  by_cases he : k = 0
  · exact (hg he).degree
  have hn : N.coeff (j+Q.natDegree) ≠ 0 := by
    rw [hk]
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr he)) (leadingCoeff_ne_zero.mpr h.nz)
  have := natDegree_eq_of_le_of_coeff_ne_zero h.bound hn
  omega

end StanleyM3.HFT.High
