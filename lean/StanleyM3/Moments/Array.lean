module
public import StanleyM3.Moments.Divided
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! Identical off-diagonal row and column multisets determine the means
and differences of the two lists. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Finset
variable {K : Type*} [Field K] {m : ℕ} {b v w : Fin m → K}

def offRow {α : Type*} (M : Fin m → Fin m → α) (i : Fin m) : Multiset α :=
  (univ.erase i).val.map (M i)

def balanced {α : Type*} (M : Fin m → Fin m → α) : Prop :=
  ∃ s : Multiset α, ∀ i, offRow M i = s ∧ offRow (fun i j => M j i) i = s

def entry (b v w : Fin m → K) (i j : Fin m) : K :=
  (w j - v i) / (b j - b i)

def slope (b : Fin m → K) (i j : Fin m) : K :=
  (alpha b i + alpha b j) / (b j - b i)

theorem row_sums (h : balanced (entry b v w)) :
    ∃ c : K, ∀ i, (∑ j ∈ univ.erase i, entry b v w i j) = c ∧
      (∑ j ∈ univ.erase i, entry b v w j i) = c := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s.sum,fun i => ⟨congrArg Multiset.sum (hs i).1,congrArg Multiset.sum (hs i).2⟩⟩

theorem mean_difference (h : balanced (entry b v w)) :
    (∃ c, ∀ i, divided b (v + w) i = c) ∧ ∀ i, paired b (v - w) i = 0 := by
  obtain ⟨c,hc⟩ := row_sums h
  constructor
  · refine ⟨c+c,fun i => ?_⟩
    conv_rhs => lhs; rw [← (hc i).1]
    conv_rhs => rhs; rw [← (hc i).2]
    rw [divided_erase,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply,Pi.add_apply,entry,entry,← neg_sub (b j) (b i),div_neg,
      ← sub_eq_add_neg,← sub_div]
    congr 1
    ring
  intro i
  have he := sub_eq_zero.mpr ((hc i).1.trans (hc i).2.symm)
  rw [← sum_sub_distrib] at he
  refine Eq.trans ?_ he
  rw [paired_erase]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.sub_apply,Pi.sub_apply,entry,entry,← neg_sub (b i) (b j),div_neg,
    ← neg_div,← sub_div]
  congr 1
  ring

variable [CharZero K]

theorem matching_forms (hb : Function.Injective b) (h : balanced (entry b v w)) :
    ∃ A β γ : K, ∀ i, v i = A + β * b i + γ * alpha b i ∧
      w i = A + β * b i - γ * alpha b i := by
  obtain ⟨⟨c,hc⟩,hd⟩ := mean_difference h
  obtain ⟨A,β,hp⟩ := divided_affine hb hc
  obtain ⟨γ,hm⟩ := paired_kernel hb hd
  refine ⟨A/2,β/2,γ/2,fun i => ?_⟩
  have he := hp i
  have hf := hm i
  rw [Pi.add_apply] at he
  rw [Pi.sub_apply] at hf
  constructor
  · linear_combination he / 2 + hf / 2
  linear_combination he / 2 - hf / 2

omit [CharZero K] in
theorem slopes_identical (hb : Function.Injective b) (h : balanced (entry b v w))
    {A β γ : K} (he : ∀ i, v i = A + β * b i + γ * alpha b i ∧
      w i = A + β * b i - γ * alpha b i) (hg : γ ≠ 0) :
    ∃ s : Multiset K, ∀ i, offRow (slope b) i = s := by
  obtain ⟨s,hs⟩ := h
  let f := fun t => (β-t)/γ
  refine ⟨s.map f,fun i => ?_⟩
  rw [← (hs i).1,offRow,offRow,Multiset.map_map]
  refine Multiset.map_congr rfl fun j hj => ?_
  have hn : b j - b i ≠ 0 := sub_ne_zero.mpr (hb.ne (mem_erase.mp (mem_val.mp hj)).1)
  simp only [Function.comp_apply,f,entry,slope,(he i).1,(he j).2]
  field_simp
  ring

end StanleyM3.Moments
