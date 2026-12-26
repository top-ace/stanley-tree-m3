module
public import StanleyM3.Pairing.Orth

/-! A first varying upper position after a missing mark. The column
starts in weight n=min(k,t), with the common prefix removed. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ}

def headMark (j n : ℕ) (z : RTree) := layer (E z j) n

def paidMark (k j n : ℕ) := scaled (k-n) (residual j n)
def paidHead (k j n : ℕ) := scaled (k-n) (headMark j n)

theorem residual_level (x : RTree) (j n i : ℕ) :
    layer (residual j n x) i = if i < n then 0 else layer (E x j) i := by
  rw [residual,StanleyM3.Path.layer_sub,initial_layer]
  split <;> simp

theorem residual_lead (x : RTree) (j n : ℕ) :
    WeightAt (residual j n x) n (headMark j n x) := by
  refine ⟨agree_zero.mpr fun i hi => ?_,?_⟩
  · rw [residual_level,ite_eq_left hi]
  rw [residual_level,ite_eq_right (lt_irrefl _)]
  rfl

structure Missing (a s k j b t n : ℕ) (l h u : Multiset RTree) : Prop
    extends Defect a 3 s k j b t l h u where
  absent : ∀ x ∈ l+h, ¬ Present x k
  cut : n = min k t

namespace Missing
variable (w : Missing a s k j b t n l h u)
include w

theorem nk : n ≤ k := w.cut.trans_le (min_le_left ..)
theorem nt : n ≤ t := w.cut.trans_le (min_le_right ..)
theorem np : 0 < n := by rw [w.cut];exact lt_min w.positive w.tpos

theorem width3 : 2*j ≤ 3*k := w.cap

theorem room3 : n + earlierIndex k s < j := by
  have := w.earlier_le
  have := w.shortSegment
  have := w.nt
  omega

theorem cost_bound : j+(k-n) < 3*k := by
  have := w.width3
  have := w.np
  have := w.later
  omega

theorem stageJ : Stage a 3 s k j (k-n) l h u := w.paid_stage w.nk w.nt

theorem prefix_E (hx : x ∈ l+h) (hy : y ∈ l+h) :
    initial (E x j) n = initial (E y j) n := by
  apply Finset.sum_congr rfl
  intro i hi
  have he := w.stageJ.last y hy x hx
  rw [Nat.sub_sub_self w.nk,slope,slope,← E_eq (w.maximal x hx),← E_eq (w.maximal y hy)] at he
  exact he i (Finset.mem_range.mp hi)

theorem E_const (hx : x ∈ l+h) : layer (E x j) 0 = 1 := by
  rw [E_eq (w.maximal x hx)]
  change layer (slope (a-j) x) 0 = 1
  rw [slope_at_zero (w.maximal x hx) w.half,bit,ite_eq_left (w.present hx),scalar,map_one]

theorem probe : Probe a 3 s k j (k-n) l h u 0 (paidMark k j n) (paidHead k j n) := by
  refine ⟨w.stageJ,w.later,fun z hz => by rw [bit,ite_eq_right (w.absent z hz)],
    w.residual_support w.nk w.nt,?_,?_⟩
  · intro z _
    have he := (weight_pure (shift_pure (k-n))).mul (residual_lead z j n)
    rw [Nat.sub_add_cancel w.nk] at he
    exact he
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  let A := shift (k-n) * initial (E x j) n - (if k-n = 0 then (1:R) else 0)
  have hl : Low j A := by
    apply Low.sub (w.stageJ.shift_low.mul (initial_low _ (by have := w.room3;omega)))
    split <;> exact low_degree (by simp)
  have h₀ : layer A 0 = 0 := by
    unfold A
    rw [StanleyM3.Path.layer_sub,layer_mul_zero_index,initial_layer,ite_eq_left w.np,
      w.E_const hx',mul_one]
    split
    · next he => rw [he,shift,pow_zero,sub_self]
    next he => rw [layer_pure_zero (shift_pure _) (Ne.symm he)];simp [layer]
  apply (Invisible.common w.stageJ hl h₀).congr
  intro y hy
  unfold A
  rw [effSlope,paidMark,scaled,residual,slope,← E_eq (w.maximal y hy),w.prefix_E hx' hy]
  ring

theorem varies (hs : n < k) : ¬ Common (l+h) (paidHead k j n) := by
  have hn : n = t := by have := w.cut;omega
  intro hc
  apply w.initialVaries
  intro x hx y hy
  have he := mul_left_cancel₀ (shift_ne (k-n)) (hc x hx y hy)
  rw [← hn,← sub_eq_zero,← w.E_diff hx hy hs]
  exact sub_eq_zero.mpr he

end Missing
end StanleyM3.Pairing

