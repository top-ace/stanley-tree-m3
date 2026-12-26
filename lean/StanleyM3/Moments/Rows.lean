module
public import StanleyM3.Moments.Newton
public import StanleyM3.Moments.Weights

/-! The row at zero is the finite logarithm, all other rows are genuine
powers of 1+x. The common truncation length only needs to kill x^N. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Finset
variable {ι A : Type*} [Fintype ι] [CommRing A] {x y : ι → A}
variable {I : Ideal A} {k N : ℕ}

theorem power_nil (hx : ∀ i, x i ∈ I) (hI : I^N = ⊥) (hk : N ≤ k) : power x k = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have h : x i ^ N = 0 := by
    have he := Ideal.pow_mem_pow (hx i) N
    rwa [hI,Ideal.mem_bot] at he
  exact pow_eq_zero_of_le hk h

theorem one_shift (a : A) (b : ℕ) :
    (1+a)^b = 1 + ∑ j ∈ range b, b.choose (j+1) • a^(j+1) := by
  rw [add_comm,add_pow,sum_range_succ']
  simp [nsmul_eq_mul,mul_comm,add_comm]

theorem shifted_power (x : ι → A) (b : ℕ) :
    power (fun i => 1 + x i) b =
      Fintype.card ι + ∑ j ∈ range b, b.choose (j+1) • power x (j+1) := by
  simp only [power,one_shift,sum_add_distrib,sum_const,card_univ,nsmul_one,smul_sum]
  rw [Finset.sum_comm]

variable [Algebra ℚ A]

def logTrunc (N : ℕ) (a : A) : A :=
  ∑ j ∈ range N, ((-1 : ℚ)^j / (j+1)) • a^(j+1)

/-- Nonnegative exponents encode an optional log row by b=0. -/
def row (N b : ℕ) (x : ι → A) : A :=
  if b = 0 then ∑ i, logTrunc N (x i) else power (fun i => 1 + x i) b

def linearRow (N b : ℕ) (x : ι → A) : A :=
  ∑ j ∈ range N, weight b j • power x (j+1)

theorem linearRow_zero (x : ι → A) (N : ℕ) : linearRow N 0 x = row N 0 x := by
  simp only [linearRow,row,ite_true,weight_log,power,logTrunc,smul_sum]
  rw [Finset.sum_comm]

theorem linearRow_mul (hx : ∀ i, x i ∈ I) (hI : I^N = ⊥) (b : ℕ) :
    (b : A) * linearRow N b x = power (fun i => 1 + x i) b - Fintype.card ι := by
  rw [shifted_power,add_sub_cancel_left,← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℚ]
  simp only [linearRow,smul_sum,smul_smul,mul_weight,Nat.cast_smul_eq_nsmul]
  refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega),zero_smul]
  intro j _ hj
  rw [power_nil hx hI (by simp only [mem_range] at hj; omega),smul_zero]

theorem linearRow_eq (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hI : I^N = ⊥)
    {b : ℕ} (h : row N b x = row N b y) : linearRow N b x = linearRow N b y := by
  rcases b.eq_zero_or_pos with rfl|hb
  · rw [linearRow_zero,linearRow_zero,h]
  apply (nat_unit A hb).mul_right_inj.mp
  rw [linearRow_mul hx hI,linearRow_mul hy hI]
  rw [row,row,ite_eq_right hb.ne',ite_eq_right hb.ne'] at h
  rw [h]

/-- Separating the first r coordinates after the nonlinear tail has
cancelled. This form also allows N < r. -/
theorem initial_powers {r : ℕ} {b : Fin r → ℕ} (hb : Function.Injective b)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hI : I^N = ⊥)
    (h : ∀ i, row N (b i) x = row N (b i) y) (q : A)
    (htail : ∀ j, r < j → q * power x j = q * power y j) :
    ∀ j, q * power x j = q * power y j := by
  let v := fun j => q * power x (j+1) - q * power y (j+1)
  have he (i : Fin r) : ∑ j ∈ range N, weight (b i) j • v j = 0 := by
    simp only [v,smul_sub,← mul_smul_comm,sum_sub_distrib,← Finset.mul_sum]
    exact sub_eq_zero.mpr (congrArg (q * ·) (linearRow_eq hx hy hI (h i)))
  have hv (i : Fin r) : ∑ j ∈ range r, weight (b i) j • v j = 0 := by
    refine Eq.trans ?_ (he i)
    refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
    · intro j _ hj
      have hj' : N ≤ j+1 := by simp only [mem_range] at hj; omega
      simp [v,power_nil hx hI hj',power_nil hy hI hj']
    intro j _ hj
    have hj' : r < j+1 := by simp only [mem_range] at hj; omega
    simp [v,htail _ hj']
  rintro (_|j)
  · simp
  rcases lt_or_ge j r with hj|hj
  · exact sub_eq_zero.mp (weight_injective hb hv j hj)
  exact htail _ (by omega)

/-- Above the number of entries the Newton recurrence contains only
products of two positive-order factors. The induction hypothesis can
therefore be applied with one more factor in the ideal. -/
theorem scaled_tail {q : A} {d : ℕ} (hq : q ∈ I ^ d)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (ih : ∀ z ∈ I ^ (d+1), ∀ j, z * power x j = z * power y j)
    (hk : Fintype.card ι < k) : q * power x k = q * power y k := by
  have hp : 0 < k := by omega
  rw [newton_power x hp,newton_power y hp,elem_vanish x hk,elem_vanish y hk,
    mul_zero,zero_sub,zero_sub,mul_neg,mul_neg,Finset.mul_sum,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hp₁,hlt⟩ := Set.mem_Ioo.mp ha'
  have hp₂ : 0 < a.2 := by have := mem_antidiagonal.mp ha; omega
  have hu : q * elem x a.1 ∈ I ^ (d+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul hq (elem_mem hx hp₁)
  have hv : q * power y a.2 ∈ I ^ (d+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul hq (power_mem hy hp₂)
  have he : (q * power y a.2) * elem x a.1 = (q * power y a.2) * elem y a.1 :=
    scaled_elem (fun j _ => ih _ hv j)
  calc
    _ = (-1) ^ a.1 * ((q * elem x a.1) * power x a.2) := by ac_rfl
    _ = (-1) ^ a.1 * ((q * power y a.2) * elem x a.1) := by rw [ih _ hu]; ac_rfl
    _ = _ := by rw [he]; ac_rfl

variable {r : ℕ} {b : Fin r → ℕ}

/-- Equal rows determine all shifted moments. Either the number of rows
reaches the number of entries, or the higher powers vanish already. -/
theorem power_eq_of_rows (hb : Function.Injective b)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hI : I^N = ⊥)
    (hr : Fintype.card ι ≤ r ∨ I^(r+1) = ⊥)
    (h : ∀ i, row N (b i) x = row N (b i) y) : ∀ j, power x j = power y j := by
  suffices ∀ s d : ℕ, N ≤ d + s → ∀ q ∈ I^d, ∀ j, q * power x j = q * power y j by
    simpa using this N 0 (by omega) 1 (by simp)
  intro s
  induction s with
  | zero =>
    intro d hd q hq j
    have hq' : q ∈ I^N := Ideal.pow_le_pow_right (by omega) hq
    rw [hI,Ideal.mem_bot] at hq'
    rw [hq',zero_mul,zero_mul]
  | succ s ih =>
    intro d hd q hq
    refine initial_powers hb hx hy hI h q fun j hj => ?_
    rcases hr with hc|hn
    · exact scaled_tail hq hx hy (ih (d+1) (by omega)) (hc.trans_lt hj)
    rw [power_nil hx hn hj,power_nil hy hn hj]

/-- Shifted powers in any nilpotent quotient of a commutative ℚ-algebra.
The optional shortened case uses just the vanishing of the next ideal power. -/
theorem powers_nilpotent (hb : Function.Injective b)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hI : I^N = ⊥)
    (hr : Fintype.card ι ≤ r ∨ I^(r+1) = ⊥)
    (h : ∀ i, row N (b i) x = row N (b i) y)
    {f : MvPolynomial ι A} (hf : f.IsSymmetric) :
    MvPolynomial.eval (fun i => 1 + x i) f = MvPolynomial.eval (fun i => 1 + y i) f := by
  have he := power_eq_of_rows hb hx hy hI hr h
  refine symmetric_of_power ?_ hf
  intro j _
  rw [shifted_power,shifted_power]
  simp_rw [he]

end StanleyM3.Moments
