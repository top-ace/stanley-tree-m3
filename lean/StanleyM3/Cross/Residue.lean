module
public import StanleyM3.Cross.Primitive

/-! A sum of proper polar parts with no simple poles cannot have nonzero
constant numerator. This is a degree argument over any field of characteristic zero. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {K ι : Type} [Field K] [DecidableEq ι] {S : Finset ι}
  {A B : ι → K[X]} {v : ι → K} {n : ι → ℕ} {c : K}

def block (v : ι → K) (n : ι → ℕ) (S : Finset ι) := ∏ i ∈ S, (X-C (v i))^(n i)

def response (v : ι → K) (n : ι → ℕ) (S : Finset ι) (A : ι → K[X]) :=
  ∑ i ∈ S, A i * block v n (S.erase i)

omit [DecidableEq ι] in
theorem block_degree (v : ι → K) (n : ι → ℕ) (S : Finset ι) :
    (block v n S).natDegree = ∑ i ∈ S,n i := by
  rw [block,natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp [natDegree_pow]

theorem block_erase (v : ι → K) (n : ι → ℕ) {i : ι} (hi : i ∈ S) :
    block v n S = (X-C (v i))^(n i) * block v n (S.erase i) :=
  (mul_prod_erase _ _ hi).symm

theorem response_degree (hh : S.Nonempty) (ha : ∀ i ∈ S, (A i).natDegree < n i) :
    (response v n S A).natDegree < (block v n S).natDegree := by
  rw [response,block_degree]
  have hp : 0 < ∑ i ∈ S, n i := sum_pos (fun i hi =>
    Nat.zero_lt_of_lt (ha i hi)) hh
  apply Nat.lt_of_le_pred hp
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [block_degree,← add_sum_erase _ _ hi]
  exact Nat.le_pred_of_lt (Nat.add_lt_add_right (ha i hi) _)

omit [DecidableEq ι] in
theorem wr_sum (A : ι → K[X]) (P : K[X]) (S : Finset ι) :
    wr (∑ i ∈ S,A i) P = ∑ i ∈ S, wr (A i) P := by
  simp only [wr,map_sum,sum_mul,sum_sub_distrib]

theorem residue_eq (hn : ∀ i ∈ S, 0 < n i)
    (he : ∀ i ∈ S, (X-C (v i))*derivative (B i)-C (n i:K)*B i = A i) :
    wr (response v n S B) (block v n S) =
      response v (fun i => n i + 1) S A * block v (fun i => n i-1) S := by
  rw [response,response,wr_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [block_erase v n hi,wr_eq,wr_polar (hn i hi) (he i hi),
    block_erase v (fun i => n i-1) hi]
  have hh : block v n (S.erase i)^2 =
      block v (fun j => n j+1) (S.erase i) * block v (fun j => n j-1) (S.erase i) := by
    rw [block,block,block,← prod_mul_distrib,← prod_pow]
    apply prod_congr rfl
    intro j hj
    have hp := hn j (mem_of_mem_erase hj)
    rw [← pow_add,← pow_mul,show n j * 2=n j+1+(n j-1) by omega]
  rw [hh]
  ring

theorem response_inj (hv : Function.Injective v)
    (ha : ∀ i ∈ S, (A i).natDegree < n i) (he : response v n S A = 0) :
    ∀ i ∈ S, A i = 0 := by
  intro i hi
  have hd : (X-C (v i))^(n i) ∣ A i * block v n (S.erase i) := by
    rw [response,← add_sum_erase _ _ hi] at he
    have hh : (X-C (v i))^(n i) ∣ ∑ j ∈ S.erase i, A j * block v n (S.erase j) := by
      apply Finset.dvd_sum
      intro j hj
      rw [block_erase v n (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩ : i ∈ S.erase j)]
      exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    exact (dvd_add_left hh).mp (by rw [he];exact dvd_zero _)
  have hc : IsCoprime ((X-C (v i))^(n i)) (block v n (S.erase i)) :=
    IsCoprime.prod_right (fun j hj => (pairwise_coprime_X_sub_C hv (mem_erase.mp hj).1.symm).pow)
  by_contra hne
  have hh := natDegree_le_of_dvd (hc.dvd_of_dvd_mul_right hd) hne
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hh
  exact (ha i hi).not_ge hh

variable [CharZero K]

theorem no_residue (hv : Function.Injective v) (hs : 2 ≤ S.card)
    (ha : ∀ i ∈ S, (A i).natDegree < n i)
    (he : response v (fun i => n i+1) S A = C c) :
    c = 0 ∧ ∀ i ∈ S, A i = 0 := by
  have hn (i) (hi : i ∈ S) : 0 < n i := Nat.zero_lt_of_lt (ha i hi)
  have hi (i) : ∃ P : K[X], i ∈ S →
      P.natDegree < n i ∧ (X-C (v i))*derivative P-C (n i:K)*P=A i := by
    by_cases h : i ∈ S
    · obtain ⟨Q,hq,e⟩ := polar_primitive (ha i h) (v i)
      exact ⟨Q,fun _ => ⟨hq,e⟩⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose B hB using hi
  have hw := residue_eq hn (B:=B) (A:=A) (v:=v) (fun i h => (hB i h).2)
  rw [he] at hw
  have hn' : (block v (fun i => n i-1) S).natDegree+S.card = (block v n S).natDegree := by
    rw [block_degree,block_degree,card_eq_sum_ones,← sum_add_distrib]
    exact sum_congr rfl fun i h => Nat.sub_add_cancel (hn i h)
  have hc : c = 0 := by
    by_contra hne
    have h₁ : C c * block v (fun i => n i-1) S ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hne) (prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (X_sub_C_ne_zero _))
    have h₂ : response v n S B ≠ 0 := by
      intro h
      rw [h,wr] at hw
      exact h₁ (by simpa using hw.symm)
    have hh := wr_high h₂ (response_degree (card_pos.mp (by omega)) (fun i h => (hB i h).1))
    rw [hw,natDegree_mul (left_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₁),natDegree_C] at hh
    omega
  rw [hc,map_zero] at he
  exact ⟨hc,response_inj hv (fun i hi => (ha i hi).trans (Nat.lt_succ_self _)) he⟩

end StanleyM3.Cross
