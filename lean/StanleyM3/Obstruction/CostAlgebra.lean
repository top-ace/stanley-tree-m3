module
public import StanleyM3.Obstruction.Candidates

/-! Detect a positive cost layer by its nonfree partial derivatives.
This works even though both marked variables have cost zero. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open M3 (cost part tailQ Free)
open MvPolynomial (pderiv)
variable {d : ℕ → ℕ} {s t i j : ℕ} {F G : R} {ν : Exp}

theorem HasCost.sub (hf : HasCost d t F) (hg : HasCost d t G) : HasCost d t (F-G) := by
  intro ν hν
  by_contra hh
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,not_ne_iff.mp (mt (hf ν) hh),
    not_ne_iff.mp (mt (hg ν) hh),sub_self] at hν
  exact hν rfl

theorem HasCost.add (hf : HasCost d t F) (hg : HasCost d t G) : HasCost d t (F+G) := by
  intro ν hν
  by_contra hh
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,not_ne_iff.mp (mt (hf ν) hh),
    not_ne_iff.mp (mt (hg ν) hh),add_zero] at hν
  exact hν rfl

theorem HasCost.scale (hf : HasCost d t F) (a : ℚ) : HasCost d t (sc a * F) := by
  intro ν hν
  rw [MvPolynomial.coeff_C_mul] at hν
  exact hf _ (right_ne_zero_of_mul hν)

theorem HasCost.mul (hf : HasCost d s F) (hg : HasCost d t G) : HasCost d (s+t) (F*G) := by
  intro ν hn
  rw [MvPolynomial.coeff_mul] at hn
  obtain ⟨⟨a,b⟩,hab,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [← show a+b=ν from mem_antidiagonal.mp hab,map_add,
    hf _ (left_ne_zero_of_mul hne),hg _ (right_ne_zero_of_mul hne)]

theorem cost_pure_var (d : ℕ → ℕ) (i : ℕ) : HasCost d (d i) (p i) := by
  intro ν hν
  rw [MvPolynomial.coeff_X] at hν
  split at hν
  · rename_i he
    rw [← he,Finsupp.weight_single,one_smul]
  exact (hν rfl).elim

theorem cost_one (d : ℕ → ℕ) : HasCost d 0 (1:R) := by
  intro ν hν
  simp [MvPolynomial.coeff_one] at hν
  rw [← hν,map_zero]

theorem no_var_coeff (hf : pderiv i F = 0) (hν : F.coeff ν ≠ 0) : ν i = 0 := by
  by_contra h
  exact M3.avoids hf ((MvPolynomial.mem_vars_iff_mem_support i).mpr
    ⟨ν,MvPolynomial.mem_support_iff.mpr hν,Finsupp.mem_support_iff.mpr h⟩)

theorem HasCost.zero (hf : HasCost d t F) (ht : 0 < t)
    (hd : ∀ i, 0 < d i → pderiv i F = 0) : F = 0 := by
  by_contra hne
  obtain ⟨ν,hν⟩ := MvPolynomial.ne_zero_iff.mp hne
  have h := hf ν hν
  have hh : Finsupp.weight d ν = 0 := by
    rw [Finsupp.weight_apply,Finsupp.sum]
    apply sum_eq_zero
    intro i hi
    have he : d i = 0 := Nat.eq_zero_of_not_pos fun e =>
      Finsupp.mem_support_iff.mp hi (no_var_coeff (hd i e) hν)
    rw [he,smul_zero]
  exact ht.ne (hh.symm.trans h)

theorem HasCost.eq (hf : HasCost d t F) (hg : HasCost d t G) (ht : 0 < t)
    (hd : ∀ i, 0 < d i → pderiv i F = pderiv i G) : F = G := by
  apply sub_eq_zero.mp
  apply (hf.sub hg).zero ht
  intro i hi
  rw [map_sub,hd i hi,sub_self]

theorem pd_part (d : ℕ → ℕ) (t : ℕ) (F : R) (i : ℕ) :
    pderiv i (part d t F) = if d i ≤ t then part d (t-d i) (pderiv i F) else 0 :=
  Pairing.cost_partial d F t i

theorem pd_part_zero (hd : t < d i) (F : R) : pderiv i (part d t F) = 0 := by
  rw [pd_part,ite_eq_right hd.not_ge]

theorem pd_part_eq (hd : d i = t) (F : R) :
    pderiv i (part d t F) = part d 0 (pderiv i F) := by
  rw [pd_part,hd,ite_eq_left le_rfl,Nat.sub_self]

theorem part_gap (hd : ∀ i, 0 < d i → t < d i) (ht : 0 < t) (F : R) :
    part d t F = 0 :=
  (cost_part d t F).zero ht (fun i hi => pd_part_zero (hd i hi) F)

theorem part_const_zero (d : ℕ → ℕ) (ht : 0 < t) (a : ℚ) : part d t (sc a) = 0 := by
  rw [part,cost,sc,MvPolynomial.aeval_C,algebraMap_apply,coeff_C,ite_eq_right ht.ne']

theorem part_extract (d : ℕ → ℕ) (t : ℕ) (F : R) (ν : Exp) (h : Finsupp.weight d ν = t) :
    (part d t F).coeff ν = F.coeff ν := by rw [part_coeff,ite_eq_left h]

theorem part_above (hd : X^t ∣ cost d F) (hi : i < t) : part d i F = 0 :=
  X_pow_dvd_iff.mp hd _ hi

theorem scalar_pd (i : ℕ) (c : ℚ) : pderiv i (sc c) = 0 := MvPolynomial.pderiv_C ..

end StanleyM3.Obstruction
