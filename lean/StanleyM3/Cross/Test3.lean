module
public import StanleyM3.Cross.Spacings

/-! A functional vanishing to first order on the slopes has two minimal entries. The third records the difference of the two contact orders. -/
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
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

structure Test3 (k σ u r : ℕ) (F Y : TripleSeries) (a b c : Fin 3) : Prop extends
    Spacing Y u r a b c where
  small : r<k
  vector : First3 σ F
  total : X^(σ+2*k) ∣ ∑ i,F i
  test : X^(σ+k+u) ∣ dot3 F Y

variable (h : Test3 k σ u r F Y a b c)
include h

theorem Test3.swap : Test3 k σ u r F Y b a c :=
  ⟨h.toSpacing.swap,h.small,h.vector,h.total,h.test⟩

theorem Test3.minor :
    X^(σ+k+u) ∣ F b*(Y b-Y a)+F c*(Y c-Y a) := by
  have hv := h.test
  rw [h.center] at hv
  have hu := h.sorted.trans_lt h.small
  exact (dvd_add_right (dvd_mul_of_dvd_left (mono_dvd h.total (by omega)) _)).mp hv

theorem Test3.second : Hit σ (F b) := by
  refine ⟨h.vector.low b,?_⟩
  intro hz
  have hu := h.sorted
  have hr := h.small
  have hb := step_low (h.vector.low b) hz
  have hc : X^(σ+1) ∣ F c := by
    apply cancel_low h.far
    rw [mul_comm (Y c-Y a)]
    exact (dvd_add_right (mono_dvd (times_low hb h.branch.1) (by omega))).mp
      (mono_dvd h.minor (by omega))
  have ha : X^(σ+1) ∣ F a := by
    have hh := h.total
    rw [h.sum] at hh
    exact (dvd_add_left hb).mp ((dvd_add_left hc).mp (mono_dvd hh (by omega)))
  obtain ⟨i,hi⟩ := h.vector.sharp
  have he : X^(σ+1) ∣ F i := by rcases h.or i with rfl|rfl|rfl <;> assumption
  exact Nat.not_succ_le_self _ (hi.bounds he)

theorem Test3.third : Hit (σ+(r-u)) (F c) := by
  have hu := h.sorted
  have hr := h.small
  apply h.far.factor
  rw [show u+(σ+(r-u))=σ+r by omega,mul_comm (Y c-Y a)]
  apply (h.second.mul h.branch).neg.congr
  apply Close.symm
  rw [Close,sub_neg_eq_add,add_comm (F c*_)]
  exact mono_dvd h.minor (by omega)

theorem Test3.entry_le (i : Fin 3) :
    ∃ n,σ ≤ n ∧ n ≤ σ+(r-u) ∧ Hit n (F i) := by
  rcases h.or i with rfl|rfl|rfl
  · exact ⟨σ,le_rfl,Nat.le_add_right ..,h.swap.second⟩
  · exact ⟨σ,le_rfl,Nat.le_add_right ..,h.second⟩
  exact ⟨_,Nat.le_add_right ..,le_rfl,h.third⟩

theorem Test3.gap {b' a' c' : Fin 3} (h' : Test3 k σ n t F Z a' b' c') :
    r-u=t-n := by
  obtain ⟨i,_,hi,hi'⟩ := h.entry_le c'
  obtain ⟨j,_,hj,hj'⟩ := h'.entry_le c
  have he := h.third.unique hj'
  have he' := h'.third.unique hi'
  omega

theorem Test3.square :
    Hit (σ+(u+r)) (dot3 F (fun i => (Y i-Y a)^2)) := by
  have hu := h.sorted
  have hr := h.small
  have hh := (h.second.mul h.branch).mul h.far'.swap
  rw [show σ+r+u=σ+(u+r) by omega] at hh
  apply hh.congr
  apply Close.symm
  have he := times_low h.minor h.far.1
  rw [Close,dot3,h.sum]
  convert mono_dvd he (show σ+(u+r)+1≤σ+k+u+u by omega) using 1
  ring

end StanleyM3.Cross
