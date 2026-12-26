module
public import StanleyM3.Pairing.NewPosition

/-! The adjusted mark J and its normalization. Multiplication by p₁ᵉ
represents the bookkeeping factor tᵉ inside the graded ring. It is
nonzero and can be cancelled in the eventual identities. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t e : ℕ}

def scaled (e : ℕ) (f : RTree → R) (x : RTree) := shift e * f x
def residual (j i : ℕ) (x : RTree) := E x j - initial (E x j) i

namespace Defect
variable (w : Defect a m s k j b t l h u)
include w

theorem old_support (e : ℕ) (hs : Stage a m s k j e l h u) :
    Supports a j e (l+h) (fun x => oldPart x j) := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hh : Low j (oldKernel x j) :=
    (low_degree (K_bound x j)).sub
      (low_degree ((bounds (upper x j)).1.trans_eq ((w.present hx').upper_order w.jpos)))
  have hm : Supports a j e (l+h) (fun y => middle y j) := by
    have h : Supports a j e (l+h)
        (fun y => ∑ i ∈ Ico 1 j, K x (j-i) * label i y) := by
      apply Supports.sum (f := fun i y => K x (j-i) * label i y)
      intro i hi
      have hip := (mem_Ico.mp hi).2
      exact (hs.coordinate hip.le (.inl hip)
        (fun d hd => w.commonBefore d (by omega))).scale
        (low_degree ((K_bound _ _).trans (Nat.sub_le ..)))
    exact h.congr (fun y hy => (w.middle_eq hx' hy).symm)
  exact ((hs.constant hh).plus hm).congr (fun z hz => by rw [oldPart,w.kernel_same hx' hz])

theorem prefix_support (e : ℕ) (hs : Stage a m s k j e l h u) :
    Supports a j e (l+h) (fun y => initial (upper y j).P t) := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  apply (hs.constant (initial_low (upper x j).P (by have := w.tj; omega : t ≤ j+1))).congr
  intro y hy
  exact sum_congr rfl fun i hi => w.initialSame i (mem_range.mp hi) x hx' y hy

theorem mark_support (hs : Stage a m s k j e l h u) :
    Supports a j e (l+h) (scaled e (newMark j t)) := by
  have hh := (w.old_support e hs).plus (w.prefix_support e hs)
  apply (hs.last_column.minus (hh.scale hs.shift_low)).congr
  intro y hy
  rw [E_split y w.jpos (w.half.trans_eq (w.maximal y hy).symm),scaled,newMark]
  ring

theorem new_first (hx : x ∈ l+h) :
    WeightAt (newMark j t x) t (upperLayer j t x) := by
  have hp := shifted_prefix (x := upper x j) (n := t)
    (by rw [(w.present hx).upper_order w.jpos]; exact w.tj)
  have hb : WeightAt (label j x) t 0 :=
    ⟨agree_zero.mpr fun _ hi => upper_low x (hi.trans w.tj),upper_low x w.tj⟩
  have he := hp.add hb
  rw [add_zero] at he
  exact he

theorem residual_support (hi : i ≤ k) (ht : i ≤ t) :
    Supports a j (k-i) (l+h) (scaled (k-i) (residual j i)) := by
  have hs := w.paid_stage hi ht
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have he (y : RTree) (hy : y ∈ l+h) : initial (E y j) i = initial (E x j) i := by
    apply sum_congr rfl
    intro n hn
    have hh := hs.last x hx' y hy
    rw [Nat.sub_sub_self hi,slope,slope,← E_eq (w.maximal x hx'),← E_eq (w.maximal y hy)] at hh
    exact hh n (mem_range.mp hn)
  apply (hs.last_column.minus (hs.constant (hs.shift_low.mul
    (initial_low (E x j) (by have := w.later;omega : i ≤ j+1))))).congr
  intro y hy
  rw [scaled,residual,he y hy,mul_sub]

end Defect

structure Here (a m s k j b t : ℕ) (l h u : Multiset RTree) : Prop
    extends Defect a m s k j b t l h u where
  here : ∀ x ∈ l+h, Present x k

namespace Here
variable (w : Here a m s k j b t l h u)
include w

theorem after : k ≤ b := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  exact w.previous_le hx' w.later (w.here x hx')

theorem small : t < j-k ∧ t < k := by
  have h₁ := w.shortSegment
  have h₂ := w.after
  have h₃ := w.width
  have h₄ := Nat.mul_le_mul_right (j-k) (show 2 ≤ m-1 by have := w.three; omega)
  omega

theorem stageJ : Stage a m s k j (k-t) l h u := w.paid_stage w.small.2.le le_rfl

theorem j_lead (hx : x ∈ l+h) :
    WeightAt (scaled (k-t) (newMark j t) x) k (scaled (k-t) (upperLayer j t) x) := by
  have ht := (weight_pure (shift_pure (k-t))).mul (w.new_first hx)
  rw [Nat.sub_add_cancel w.small.2.le] at ht
  exact ht

end Here
end StanleyM3.Pairing

