module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! ## Three rows over a commutative ring

D and S denote the paired differences and sums. Eliminate one entry
of column V with column U. The resulting difference has sum zero,
one zero entry and zero inner product with the corresponding sum.
A single unit difference in that sum forces the difference to vanish.
The mixed equations then put every column on the same line. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Details.Reflection
open Finset

variable {A ι : Type*} [CommRing A]
variable {i j k : Fin 3} {D S : ι → Fin 3 → A} {U V : ι}

theorem trio (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (univ : Finset (Fin 3)) = {i,j,k} := by
  symm
  exact eq_of_subset_of_card_le (subset_univ _) (by simp [hij,hik,hjk])

theorem sum_three (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 → A) :
    ∑ b, f b = f i + f j + f k := by
  rw [trio hij hik hjk]
  simp [hij,hik,hjk,add_assoc]

def dot (f g : Fin 3 → A) := ∑ b, f b * g b

def comb (a b : A) (f g : Fin 3 → A) (i : Fin 3) := a*f i - b*g i

theorem first_comb (a b : A) (f g : Fin 3 → A) :
    ∑ i, comb a b f g i = a * ∑ i, f i - b * ∑ i, g i := by
  simp only [comb,sum_sub_distrib,mul_sum]

theorem dot_left (a b : A) (f g u : Fin 3 → A) :
    dot (comb a b f g) u = a * dot f u - b * dot g u := by
  simp only [dot,comb,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]

theorem dot_right (a b : A) (f g u : Fin 3 → A) :
    dot u (comb a b f g) = a * dot u f - b * dot u g := by
  simp only [dot,comb,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm]

/-- The remaining two entries of W differ by a unit. -/
def Separates (i : Fin 3) (W : Fin 3 → A) : Prop :=
  ∀ j k, i ≠ j → i ≠ k → j ≠ k → IsUnit (W j-W k)

theorem kill {W Y : Fin 3 → A} (hw : Separates i W) (h₀ : Y i = 0)
    (h₁ : ∑ b, Y b = 0) (h₂ : dot Y W = 0) : Y = 0 := by
  funext j
  change Y j = 0
  by_cases hij : i = j
  · exact hij ▸ h₀
  have he : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k,hik,hjk⟩ := he i j
  rw [sum_three hij hik hjk,h₀,zero_add] at h₁
  rw [dot,sum_three hij hik hjk,h₀,zero_mul,zero_add] at h₂
  apply (hw j k hij hik hjk).mul_right_cancel
  linear_combination h₂ - W k * h₁

structure Laws (D S : ι → Fin 3 → A) : Prop where
  trace : ∀ Z, ∑ b, D Z b = 0
  square : ∀ Z, dot (D Z) (S Z) = 0
  mixed : ∀ Z W, dot (D Z) (S W) + dot (D W) (S Z) = 0

def remove (D S : ι → Fin 3 → A) (U V : ι) (i : Fin 3) :=
  comb (D U i) (D V i) (S V) (S U)

namespace Laws
variable (h : Laws D S)
include h

theorem diagonal (U V : ι) (i : Fin 3) :
    dot (remove D D U V i) (remove D S U V i) = 0 := by
  rw [remove,remove,dot_left,dot_right,dot_right,h.square,h.square]
  linear_combination -D U i * D V i * h.mixed V U

theorem zero (U V : ι) (i : Fin 3) (hs : Separates i (remove D S U V i)) :
    remove D D U V i = 0 := by
  apply kill hs _ _ (h.diagonal U V i)
  · rw [remove,comb,mul_comm,sub_self]
  rw [remove,first_comb,h.trace,h.trace,mul_zero,mul_zero,sub_self]

theorem perpendicular (hs : Separates i (remove D S U V i)) (Z : ι) :
    dot (D Z) (remove D S U V i) = 0 := by
  have hz := congrArg (fun f => dot f (S Z)) (h.zero U V i hs)
  have hb : dot 0 (S Z) = 0 := by simp [dot]
  change dot (remove D D U V i) (S Z) = _ at hz
  rw [remove,dot_left,hb] at hz
  rw [remove,dot_right]
  linear_combination D U i * h.mixed Z V - D V i * h.mixed Z U - hz

theorem parallel (hs : Separates i (remove D S U V i)) (Z : ι) :
    remove D D U Z i = 0 := by
  apply kill hs
  · rw [remove,comb,mul_comm,sub_self]
  · rw [remove,first_comb,h.trace,h.trace,mul_zero,mul_zero,sub_self]
  change dot (comb _ _ _ _) (remove D S U V i) = 0
  rw [dot_left,h.perpendicular hs,h.perpendicular hs,mul_zero,mul_zero,sub_self]

theorem proportional (hs : Separates i (remove D S U V i)) (Z : ι) (b : Fin 3) :
    D U i * D Z b = D Z i * D U b :=
  sub_eq_zero.mp (congrFun (h.parallel hs Z) b)

theorem orthogonal (hs : Separates i (remove D S U V i)) (hu : IsUnit (D U i))
    (Z : ι) : dot (D U) (S Z) = 0 := by
  have hz := congrArg (fun f => dot f (S U)) (h.parallel hs Z)
  change dot (remove D D U Z i) (S U) = dot 0 (S U) at hz
  rw [remove,dot_left,h.square] at hz
  have hb : dot 0 (S U) = 0 := by simp [dot]
  rw [hb] at hz
  apply hu.mul_left_cancel
  linear_combination D U i * h.mixed U Z - hz

end Laws

variable {B : Type*} [CommRing B]

def diff (P Q : ι → Fin 3 → A) (Z : ι) (i : Fin 3) := P Z i - Q Z i
def total (P Q : ι → Fin 3 → A) (Z : ι) (i : Fin 3) := P Z i + Q Z i

/-- The square equations use only equality of diagonal second moments,
so no division by two in the target ring is needed. -/
theorem of_moments {P Q : ι → Fin 3 → A}
    (h₁ : ∀ Z, ∑ i, P Z i = ∑ i, Q Z i)
    (h₂ : ∀ Z W, ∑ i, P Z i * P W i = ∑ i, Q Z i * Q W i) :
    Laws (diff P Q) (total P Q) := by
  constructor
  · intro Z
    simp only [diff,sum_sub_distrib,h₁,sub_self]
  · intro Z
    refine (show dot (diff P Q Z) (total P Q Z) =
      ∑ i, (P Z i*P Z i - Q Z i*Q Z i) from ?_).trans ?_
    · exact sum_congr rfl fun _ _ => by rw [diff,total]; ring
    rw [sum_sub_distrib,h₂,sub_self]
  intro Z W
  rw [dot,dot,← sum_add_distrib]
  trans ∑ i, 2*(P Z i*P W i - Q Z i*Q W i)
  · exact sum_congr rfl fun _ _ => by simp only [diff,total]; ring
  rw [← mul_sum,sum_sub_distrib,h₂,sub_self,mul_zero]

theorem map_moments (π : A →+* B) {P Q : ι → Fin 3 → A}
    (h₁ : ∀ Z, π (∑ i, P Z i) = π (∑ i, Q Z i))
    (h₂ : ∀ Z W, π (∑ i, P Z i * P W i) = π (∑ i, Q Z i * Q W i)) :
    Laws (fun Z i => π (diff P Q Z i)) (fun Z i => π (total P Q Z i)) := by
  have hl := of_moments (P := fun Z i => π (P Z i)) (Q := fun Z i => π (Q Z i))
    (fun Z => by simpa only [map_sum] using h₁ Z)
    (fun Z W => by simpa only [map_sum,map_mul] using h₂ Z W)
  simp only [diff,total,map_add,map_sub]
  exact hl

theorem map_remove (π : A →+* B) (D S : ι → Fin 3 → A) (U V : ι) (i j : Fin 3) :
    π (remove D S U V i j) =
      remove (fun Z b => π (D Z b)) (fun Z b => π (S Z b)) U V i j := by
  rw [remove,remove,comb,comb,map_sub,map_mul,map_mul]

/-- At the residue level, the mean of V cannot coincide at the two
entries complementary to a nonzero entry of the difference of U. -/
theorem residue_ne [IsDomain A] (h : Laws D S) (hu : D U i ≠ 0)
    (hv : ∀ b, D V b = 0) (hc : ∃ r s, S V r ≠ S V s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    remove D S U V i j - remove D S U V i k ≠ 0 := by
  have ht := h.trace U
  have hm := h.mixed U V
  simp only [dot,hv,zero_mul,sum_const_zero,add_zero] at hm
  rw [sum_three hij hik hjk] at ht hm
  simp only [remove,comb,hv,zero_mul,sub_zero,← mul_sub]
  refine mul_ne_zero hu (sub_ne_zero.mpr ?_)
  intro he
  rw [he] at hm
  have he' : S V i = S V k := by
    have hh : D U i * (S V i-S V k) = 0 := by
      linear_combination hm - S V k * ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hu)
  have common (b : Fin 3) : S V b = S V k := by
    have hb := mem_univ b
    rw [trio hij hik hjk,mem_insert,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl <;> first | assumption | rfl
  obtain ⟨r,s,hne⟩ := hc
  exact hne ((common r).trans (common s).symm)

end StanleyM3.Details.Reflection
