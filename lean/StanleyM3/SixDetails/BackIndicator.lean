module
public import StanleyM3.Cross.Proceed

/-! Keep the complete position indicator equation, including indices
below the shift and zero indicators at the shifted index. -/
@[expose] public section
noncomputable section
namespace StanleyM3.SixDetails
open Polynomial Finset RTree M3 StanleyM3.Path Cross
open StanleyM3.Disjoint (Series Close mono_dvd)
open scoped Classical
variable {a s c k w H J d e δ n i κ K h₀ d₀ A₀ g D V V₀ V₁ R₁ σ : ℕ}
variable {l h u v : Multiset RTree}
variable {x y W U W₀ : Fin 3 → RTree} {P P₀ : Fin 3 → List RTree} {T : List RTree}
variable {F : TripleSeries} {A : Series} {z : RTree}

def indicator (z : RTree) (n : ℕ) : ℤ := if Present z n then 1 else 0

theorem bit_cast (z : RTree) (n : ℕ) (A : Series) :
    bit z n A=C (indicator z n : ℚ[X])*A := by
  unfold bit indicator
  split <;> simp

theorem pattern_total (z : RTree) (hn : n ≤ i) (κ : ℕ) (A : Series) :
    ∑ b ∈ range (i+1),pattern3 z i n κ b A =
      bit z i A-bit z n A+(if κ≤n then bit z (n-κ) A else 0) := by
  by_cases hk : κ≤n
  · rw [ite_eq_left hk];exact pattern3_sum z hn hk A
  simp only [pattern3,sum_add_distrib,sum_ite_eq',mem_range,show i < i+1 by omega,
    show n < i+1 by omega,show ∀ b,b+κ≠n from fun _ => by omega,ite_true,ite_false,
    ite_eq_right hk,sum_const_zero,sub_eq_add_neg]

theorem indicator_cancel {N : ℕ} (ha : Hit i A)
    (he : X^(i+1) ∣ bit z N A-bit z n A+(if κ≤n then bit z (n-κ) A else 0)) :
    indicator z N=indicator z n-(if κ≤n then indicator z (n-κ) else 0) := by
  let d := if κ≤n then indicator z (n-κ) else 0
  have hh : (if κ≤n then bit z (n-κ) A else 0)=C (d : ℚ[X])*A := by
    unfold d
    split
    · exact bit_cast ..
    simp
  rw [hh,bit_cast,bit_cast,← sub_mul,← add_mul,← map_sub,← map_add,← Int.cast_sub,
    ← Int.cast_add] at he
  have hv := X_pow_dvd_iff.mp he _ (Nat.lt_succ_self _)
  rw [coeff_C_mul] at hv
  have h₀ : indicator z N-indicator z n+d=0 :=
    Int.cast_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right ha.2)
  show indicator z N=indicator z n-d
  omega

variable (r : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T F)
include r

theorem local_indicator (hn : n < H-g) (hc : Known l h (K+A₀) n)
    (he : X^(σ+k+V₁) ∣ dot3 F (cutE a (K+A₀+n) x)) :
    indicator (cutAt x K 0) (A₀+n) = indicator (cutAt x K 0) n -
      (if κ≤n then indicator (cutAt x K 0) (n-κ) else 0) := by
  have hh := Close.sum (range (A₀+n+1)) (fun b hb =>
    r.slice_pattern hn hc (Nat.le_of_lt_succ (mem_range.mp hb)))
  rw [pattern_total _ (Nat.le_add_left n A₀)] at hh
  have hv := r.dot_sliced hn hc r.vector.low
  exact indicator_cancel r.critical ((hv.trans hh).symm.dvd
    (mono_dvd he (by have := r.young.beta_lt;omega)))

theorem global_indicator (hn : n < H-g) (hc : Known l h (K+A₀) n)
    (he : X^(σ+k+V₁) ∣ dot3 F (cutE a (K+A₀+n) x)) (hz : z∈l+h) :
    indicator z (K+A₀+n) = indicator z (K+n) -
      (if κ≤n then indicator z (K+(n-κ)) else 0) := by
  have hb : 2*(K+A₀+n)<a := by
    have := r.plenty
    have := r.young.bound
    have := r.young.order
    have := r.level_lt
    omega
  have hK := r.present_J _ (r.left_mem 0)
  have ht (t : ℕ) (ht : t≤A₀+n) :
      indicator (cutAt x K 0) t=indicator z (K+t) := by
    have hi : Present (lower (x 0) K) t ↔ Present z (K+t) := by
      rw [present_shift hK (by rw [r.left_order];omega)]
      exact Iff.of_eq (r.table.present r.maximal (by omega) _ (r.left_mem 0) _ hz)
    simp only [indicator,cutAt,hi]
  have hh := local_indicator r hn hc he
  rw [ht _ le_rfl,ht n (by omega),ht (n-κ) (by omega),← add_assoc] at hh
  exact hh

end StanleyM3.SixDetails
