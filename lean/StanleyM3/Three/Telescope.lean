module
public import StanleyM3.Three.LastD

/-! The signed indicators telescope to a nonempty set of actual
positions. Pairwise cancellation under index complementation would
force the same sum to be zero. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
open Finset
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]}

theorem Source.telescope (s₀ : Source p x y j d n f) (hx : x ∈ l+h) :
    ∑ i ∈ range (p.b+1), swing x j n f i ≠ 0 := by
  have hj := s₀.upto
  have hn := s₀.n_lt
  have hb := p.lower
  have hn' := s₀.positive
  have he : ∑ i ∈ range (p.b+1), event x j f (i-n) =
      ∑ i ∈ range (p.b+1-n), event x j f i := by
    rw [show p.b+1=n+(p.b+1-n) by omega,sum_range_add,
      sum_eq_zero (fun i hi => event_below
        (by have := mem_range.mp hi; have := s₀.j_pos;omega : i-n<j)),zero_add,
      Nat.add_sub_cancel_left]
    simp only [Nat.add_sub_cancel_left]
  simp only [swing,sum_sub_distrib,he]
  rw [← sum_range_add_sum_Ico (event x j f) (show p.b+1-n ≤ p.b+1 by omega),
    add_sub_cancel_left]
  unfold event
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_ne_zero _ s₀.ne
  have hv : 0 < ((Ico (p.b+1-n) (p.b+1)).filter (fun i => j ≤ i ∧ Present x i)).card :=
    card_pos.mpr ⟨p.b,mem_filter.mpr ⟨mem_Ico.mpr (by omega),hj,p.present hx⟩⟩
  exact Nat.cast_ne_zero.mpr hv.ne'

theorem reflected_sum (M b : ℕ) (g : ℕ → ℚ[X])
    (h₀ : ∀ i ≤ b, g i ≠ 0 → i ≤ M ∧ M-i ≤ b)
    (he : ∀ i ≤ b, ∀ j ≤ b, i+j=M → g i + g j = 0) :
    ∑ i ∈ range (b+1), g i = 0 := by
  let S := (range (b+1)).filter (fun i => i ≤ M ∧ M-i ≤ b)
  have hm (i) : i ∈ S ↔ i ≤ b ∧ i ≤ M ∧ M-i ≤ b := by
    simp only [S,mem_filter,mem_range,Nat.lt_succ_iff]
  have hS : ∑ i ∈ S, g i = ∑ i ∈ range (b+1), g i := by
    apply sum_subset (filter_subset ..)
    intro i hi hn
    by_contra h
    have h₁ : i ≤ b := Nat.le_of_lt_succ (mem_range.mp hi)
    exact hn ((hm i).mpr ⟨h₁,h₀ i h₁ h⟩)
  have hh : ∑ i ∈ S, g (M-i) = ∑ i ∈ S, g i := by
    apply sum_bij (fun i _ => M-i)
    · intro i hi
      have := (hm _).mp hi
      rw [hm];omega
    · intro i hi j hj hij
      have := (hm _).mp hi
      have := (hm _).mp hj
      omega
    · intro i hi
      have := (hm _).mp hi
      exact ⟨M-i,(hm _).mpr (by omega),by omega⟩
    intro i _
    rfl
  rw [← hS]
  apply mul_left_cancel₀ (two_ne_zero : (2:ℚ[X]) ≠ 0)
  rw [two_mul,mul_zero]
  have ht : ∑ i ∈ S, (g i+g (M-i)) = 0 := by
    refine sum_eq_zero ?_
    intro i hi
    have := (hm _).mp hi
    exact he i this.1 _ this.2.2 (by omega)
  rwa [sum_add_distrib,hh] at ht

end StanleyM3.Three

