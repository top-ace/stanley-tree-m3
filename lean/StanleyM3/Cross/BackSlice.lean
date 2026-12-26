module
public import StanleyM3.Cross.BackCell

/-! Summing the three possible nonzero contributions gives the shift identity of the path indicators. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (p₁ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T F)
variable (hn : n < H-g) (hc : Known l h (K+A₀) n)

def bit (z : RTree) (b : ℕ) (A : Series) := if Present z b then A else 0

def pattern3 (z : RTree) (N n κ b : ℕ) (A : Series) :=
  (if b=N then bit z b A else 0) + (if b=n then -bit z b A else 0) +
    (if b+κ=n then bit z b A else 0)

theorem pattern3_sum (z : RTree) (hn : n≤N) (hk : κ≤n) (A : Series) :
    ∑ b ∈ range (N+1),pattern3 z N n κ b A =
      bit z N A - bit z n A + bit z (n-κ) A := by
  have he (b : ℕ) : b+κ=n ↔ b=n-κ := by omega
  simp only [pattern3,he,sum_add_distrib,sum_ite_eq',mem_range,
    show N<N+1 by omega,show n<N+1 by omega,show n-κ<N+1 by omega,ite_true,sub_eq_add_neg]

theorem bit_step (hh : Hit i A) (hp : Present z (n-κ))
    (he : X^(i+1) ∣ bit z N A-bit z n A+bit z (n-κ) A) :
    Present z n ∧ ¬Present z N := by
  have hv := X_pow_dvd_iff.mp he i (Nat.lt_succ_self _)
  unfold bit at hv
  rw [ite_eq_left hp] at hv
  by_cases hn : Present z n
  · refine ⟨hn,?_⟩
    intro hN
    rw [ite_eq_left hn,ite_eq_left hN,sub_self,zero_add] at hv
    exact hh.2 hv
  rw [ite_eq_right hn,sub_zero] at hv
  split at hv
  · rw [coeff_add,← two_mul] at hv
    exact (hh.2 ((mul_eq_zero.mp hv).resolve_left (by norm_num))).elim
  rw [zero_add] at hv
  exact (hh.2 hv).elim

include p₁ hn hc

theorem Reversal.slice_pattern (hb : b≤A₀+n) :
    Close (σ+(V₁+R₁)+1) (dot3 F (slice x K (A₀+n) b))
      (pattern3 (cutAt x K 0) (A₀+n) n κ b (dot3 F (cutC (K+A₀) x))) := by
  by_cases hp : Present (cutAt x K 0) b
  · have hv := p₁.young.bound
    have hA := p₁.step_lt
    rw [pattern3,bit,ite_eq_left hp]
    rcases lt_or_ge b A₀ with hh|hh
    · rw [ite_eq_right (by omega : b≠A₀+n),zero_add]
      exact p₁.before_shift hh hp n
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [ite_eq_right (by omega : A₀+t≠n),ite_eq_right (by omega : A₀+t+κ≠n),
      add_zero,add_zero]
    simp only [Nat.add_right_inj]
    exact p₁.after_value hn hc p₁.vector p₁.mass p₁.critical (by omega : t≤n) hp
  simp [pattern3,bit,hp,slice,dot3,Close]

theorem Reversal.indicators (hk : κ≤n) (hp : Present (cutAt x K 0) (n-κ))
    (he : X^(σ+k+V₁) ∣ dot3 F (cutE a (K+A₀+n) x)) :
    Present (cutAt x K 0) n ∧ ¬Present (cutAt x K 0) (A₀+n) := by
  have hh := Close.sum (range (A₀+n+1)) (fun b hb =>
    p₁.slice_pattern hn hc (Nat.le_of_lt_succ (mem_range.mp hb)))
  rw [pattern3_sum _ (Nat.le_add_left n A₀) hk] at hh
  have hv := p₁.dot_sliced hn hc p₁.vector.low
  exact bit_step p₁.critical hp ((hv.trans hh).symm.dvd
    (mono_dvd he (by have := p₁.young.beta_lt;omega)))

end StanleyM3.Cross
