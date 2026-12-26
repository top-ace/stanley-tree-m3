module
public import StanleyM3.Moments.Nodal
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Plane geometry of the residue rows. A finite rational specialization
is enough, so direction comparisons can be made over ℚ. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
abbrev V := ℚ × ℚ
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}

def det (u v : V) : ℚ := u.1*v.2-u.2*v.1
def dot (u v : V) : ℚ := u.1*v.1+u.2*v.2

theorem det_swap (u v : V) : det u v = -det v u := by unfold det; ring
@[simp] theorem det_self (u : V) : det u u = 0 := by unfold det; ring
@[simp] theorem det_zero (u : V) : det u 0 = 0 := by simp [det]
@[simp] theorem zero_det (u : V) : det 0 u = 0 := by simp [det]
@[simp] theorem det_add (u v w : V) : det u (v+w) = det u v + det u w := by simp [det]; ring
@[simp] theorem det_sub (u v w : V) : det u (v-w) = det u v - det u w := by simp [det]; ring
@[simp] theorem det_neg (u v : V) : det u (-v) = -det u v := by simp [det]; ring
@[simp] theorem det_scale (c : ℚ) (u v : V) : det u (c • v) = c * det u v := by simp [det]; ring
@[simp] theorem add_det (u v w : V) : det (u+v) w = det u w + det v w := by simp [det]; ring
@[simp] theorem sub_det (u v w : V) : det (u-v) w = det u w - det v w := by simp [det]; ring
@[simp] theorem neg_det (u v : V) : det (-u) v = -det u v := by simp [det]; ring
@[simp] theorem scale_det (c : ℚ) (u v : V) : det (c • u) v = c * det u v := by simp [det]; ring

@[simp] theorem dot_zero (u : V) : dot u 0 = 0 := by simp [dot]
@[simp] theorem dot_add (u v w : V) : dot u (v+w) = dot u v + dot u w := by simp [dot]; ring
@[simp] theorem dot_sub (u v w : V) : dot u (v-w) = dot u v - dot u w := by simp [dot]; ring
@[simp] theorem dot_scale (c : ℚ) (u v : V) : dot u (c • v) = c * dot u v := by simp [dot]; ring

theorem dot_pos (hu : u ≠ 0) : 0 < dot u u := by
  unfold dot
  by_cases h : u.1=0
  · have hh : u.2 ≠ 0 := fun he => hu (Prod.ext h he)
    rw [h,zero_mul,zero_add]; exact mul_self_pos.mpr hh
  exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

theorem parallel (hd : d ≠ 0) (hv : det d v = 0) : ∃ c : ℚ, v = c • d := by
  by_cases h : d.1 = 0
  · have hh : d.2 ≠ 0 := fun he => hd (Prod.ext h he)
    refine ⟨v.2/d.2,Prod.ext ?_ ?_⟩ <;>
      simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
    unfold det at hv
    linear_combination -hv
  refine ⟨v.1/d.1,Prod.ext ?_ ?_⟩ <;>
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
  unfold det at hv
  linear_combination hv

theorem parallel_nonzero (hd : d ≠ 0) (hv : v ≠ 0) (he : det d v = 0) :
    ∃ c : ℚ, c ≠ 0 ∧ v = c • d := by
  obtain ⟨c,rfl⟩ := parallel hd he
  exact ⟨c,fun h => hv (by rw [h,zero_smul]),rfl⟩

theorem dot_nonzero (hd : d ≠ 0) (hv : v ≠ 0) (he : det d v = 0) :
    dot d v ≠ 0 := by
  obtain ⟨c,hc,rfl⟩ := parallel_nonzero hd hv he
  rw [dot_scale]; exact mul_ne_zero hc (dot_pos hd).ne'

theorem axes (hd : d ≠ 0) (hx : det d u = det d v) (hy : dot d u = dot d v) :
    u=v := by
  by_contra hn
  exact dot_nonzero hd (sub_ne_zero.mpr hn) (by rw [det_sub,hx,sub_self])
    (by rw [dot_sub,hy,sub_self])

theorem trans (hd : d ≠ 0) (hu : det d u=0) (hv : det d v=0) : det u v=0 := by
  obtain ⟨c,rfl⟩ := parallel hd hu
  simp [hv]

theorem det_eq (hd : d ≠ 0) (hv : v ≠ 0) (he : det d v=0) (u : V) :
    det d u = 0 ↔ det v u = 0 := by
  obtain ⟨c,hc,rfl⟩ := parallel_nonzero hd hv he
  simp [hc]

theorem det_flip : det u v = 0 ↔ det v u = 0 := by rw [det_swap,neg_eq_zero]

theorem basis_zero (h : det x y ≠ 0) (hx : det x z = 0) (hy : det y z = 0) :
    z=0 := by
  by_contra hz
  exact h (trans hz (det_flip.mp hx) (det_flip.mp hy))

theorem det_coords (u x y : V) :
    det u x * dot u y - dot u x * det u y = -dot u u * det x y := by
  unfold det dot; ring


def count (d : V) (F : Fin m → V) : ℕ := #{i | det d (F i) = 0}

def Wide (A B : Fin m → V) := ∀ d : V, d ≠ 0 → ∀ c : ℚ,
  (∀ i, det d (A i) = c) → (∀ i, det d (B i) = c) → False

def Separate (A B : Fin m → V) := ∀ i j, A i ≠ B j

def Clean (D : Fin m → Fin m → V) :=
  ∀ i j k, j ≠ k → det (D i j) (D i k) ≠ 0

def rev (D : Fin m → Fin m → V) (j i : Fin m) := -D i j

theorem count_pos {F : Fin m → V} (he : det d (F i) = 0) : 0 < count d F :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,he⟩⟩

theorem count_exists {F : Fin m → V} (he : 0 < count d F) :
    ∃ i, det d (F i) = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp he
  exact ⟨i,(mem_filter.mp hi).2⟩

theorem count_repeat {F : Fin m → V} (hij : i ≠ j)
    (hi : det d (F i)=0) (hj : det d (F j)=0) : 1 < count d F := by
  refine one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩,j,mem_filter.mpr ⟨mem_univ j,hj⟩,hij⟩

theorem count_neg (d : V) (F : Fin m → V) : count d (fun i => -F i) = count d F := by
  simp [count]

structure Deck (A B : Fin m → V) (D : Fin m → Fin m → V) : Prop where
  size : 4 ≤ m
  wide : Wide A B
  nz : ∀ i j, D i j ≠ 0
  node : ∀ i j, A i ≠ B j → D i j = B j - A i
  rows : ∀ d, d ≠ 0 → ∀ i j, count d (D i) = count d (D j)
  cols : ∀ d, d ≠ 0 → ∀ i j, count d (D i) = count d (fun k => D k j)

namespace Deck
variable (g : Deck A B D)
include g

theorem swap : Deck B A (rev D) := by
  refine ⟨g.size,fun d hd c hb ha => g.wide d hd c ha hb,fun i j => neg_ne_zero.mpr (g.nz j i),
    ?_,?_,?_⟩
  · intro i j h
    rw [rev,g.node j i h.symm,neg_sub]
  · intro d hd i j
    simp only [count,rev,det_neg,neg_eq_zero]
    exact (g.cols d hd i i).symm.trans (g.cols d hd i j)
  intro d hd i j
  simp only [count,rev,det_neg,neg_eq_zero]
  exact (g.cols d hd j i).symm

theorem direction (i j k : Fin m) : ∃ t, det (D i j) (D k t) = 0 := by
  apply count_exists
  rw [g.rows _ (g.nz i j) k i]
  exact count_pos (i := j) (det_self _)

theorem movement (_hd : d ≠ 0) (he : det d (D i j) = 0) :
    det d (A i) = det d (B j) := by
  by_cases hh : A i = B j
  · rw [hh]
  rw [g.node i j hh,det_sub] at he
  exact (sub_eq_zero.mp he).symm

theorem wide_side (hd : d ≠ 0) {c : ℚ} (he : ∀ i, det d (A i) = c) :
    ∀ i j, det d (D i j) ≠ 0 := by
  intro i j hh
  apply g.wide d hd c he
  intro k
  have hp : 0 < count d (fun z => D z k) := by
    rw [← g.cols d hd i k]
    exact count_pos hh
  obtain ⟨z,hz⟩ := count_exists hp
  exact (g.movement hd hz).symm.trans (he z)

theorem clean_swap (hc : Clean D) : Clean (rev D) := by
  intro i j k hjk
  simp only [rev,det_neg,neg_det,neg_neg]
  intro h
  have he : 1 < count (D j i) (fun z => D z i) := count_repeat hjk (det_self _) h
  rw [← g.cols _ (g.nz j i) j i] at he
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp he
  exact hc j u v huv (trans (g.nz j i) (mem_filter.mp hu).2 (mem_filter.mp hv).2)

end Deck

end StanleyM3.Disjoint.Plot
