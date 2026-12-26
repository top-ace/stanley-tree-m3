module
public import StanleyM3.Disjoint.Faces

/-! Some class has a nonvanishing reciprocal sum at the greatest
contact. A double count proves this over every characteristic-zero
field, with all multiplicities retained. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree
open scoped Classical
variable {K : Type} [Field K]
variable {q m : ℕ} {A B : K[X]}

def depth (A B : K[X]) := (B-A).natTrailingDegree
def residue (q : ℕ) (A B : K[X]) : K :=
  if depth A B = q then (B-A).trailingCoeff⁻¹ else 0

theorem same_depth (A : K[X]) : depth A A = 0 := by simp [depth]

theorem depth_comm (A B : K[X]) : depth A B = depth B A := by
  rw [depth,depth,← neg_sub A,natTrailingDegree_neg]

theorem residue_anti (q : ℕ) (A B : K[X]) : residue q A B = -residue q B A := by
  rw [residue,residue,depth_comm]
  split
  · rw [← neg_sub A,trailingCoeff_neg,inv_neg]
  rw [neg_zero]

theorem residue_calc (hq : 0 < q) (A B : K[X]) :
    (B.coeff q - A.coeff q) * residue q A B =
      if depth A B = q then 1 else 0 := by
  rw [residue]
  split
  · rename_i he
    have hn : B-A ≠ 0 := by
      intro hh
      rw [depth,hh,natTrailingDegree_zero] at he
      exact hq.ne he
    rw [← coeff_sub,← he,depth]
    exact mul_inv_cancel₀ (trailingCoeff_ne_zero.mpr hn)
  rw [mul_zero]

variable [CharZero K]

theorem nonzero_residue (hq : 0 < q) (b : Fin m → K[X])
    (ht : ∃ i j, depth (b i) (b j) = q) :
    ∃ i, (∑ j, residue q (b i) (b j)) ≠ 0 := by
  by_contra! hz
  let f (i j : Fin m) := (b i).coeff q * residue q (b i) (b j)
  let M := (univ : Finset (Fin m × Fin m)).filter (fun t => depth (b t.1) (b t.2) = q)
  have hm : 0 < M.card := by
    obtain ⟨i,j,h⟩ := ht
    exact card_pos.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hc (i j : Fin m) : -f j i - f i j =
      if depth (b i) (b j) = q then 1 else 0 := by
    unfold f
    rw [← residue_calc hq,sub_mul,residue_anti q (b i) (b j)]
    ring
  have hh : (∑ i, ∑ j, f i j) = 0 := by
    unfold f
    simp only [← mul_sum,hz,mul_zero,sum_const_zero]
  have he : (M.card : K) =
      ∑ i, ∑ j, (if depth (b i) (b j) = q then (1:K) else 0) := by
    rw [← Fintype.sum_prod_type' (fun i j => if depth (b i) (b j) = q then (1:K) else 0),
      ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [← hc,sum_sub_distrib,sum_neg_distrib] at he
  rw [sum_comm (f := fun i j => f j i),hh,neg_zero,sub_zero] at he
  exact Nat.cast_ne_zero.mpr hm.ne' he

theorem maximum_row {h : Multiset RTree} (g : RTree → K[X])
    (hv : ¬M3.Common h g) (hp : ∀ x ∈ h, ∀ y ∈ h, g x ≠ g y → 0 < depth (g x) (g y)) :
    ∃ x ∈ h, ∃ q, 0 < q ∧ (∀ y ∈ h, depth (g x) (g y) ≤ q) ∧
      (h.map fun y => residue q (g x) (g y)).sum ≠ 0 := by
  obtain ⟨xs,hx⟩ := M3.listing h rfl
  have mem (i) : xs i ∈ h := by rw [← hx]; exact Multiset.mem_map_of_mem _ (by simp)
  have cov (x) (h₁ : x ∈ h) : ∃ i, xs i = x := by
    rw [← hx] at h₁
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp h₁
    exact ⟨i,hi⟩
  unfold M3.Common at hv
  push Not at hv
  obtain ⟨x,h₁,y,h₂,he⟩ := hv
  obtain ⟨i,rfl⟩ := cov x h₁
  obtain ⟨j,rfl⟩ := cov y h₂
  let d (t : Fin h.card × Fin h.card) := depth (g (xs t.1)) (g (xs t.2))
  obtain ⟨t,_,ht⟩ := exists_max_image univ d ⟨(i,j),mem_univ _⟩
  have hq := (hp _ h₁ _ h₂ he).trans_le (ht (i,j) (mem_univ _))
  obtain ⟨z,hz⟩ := nonzero_residue hq (fun u => g (xs u)) ⟨t.1,t.2,rfl⟩
  refine ⟨xs z,mem z,d t,hq,?_,?_⟩
  · intro y hy
    obtain ⟨v,rfl⟩ := cov y hy
    exact ht (z,v) (mem_univ _)
  rw [M3.list_sum hx]; exact hz

end StanleyM3.Disjoint
