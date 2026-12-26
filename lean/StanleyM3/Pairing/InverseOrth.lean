module
public import StanleyM3.Pairing.OrthWeights

/-! The logarithmic comparisons for the inverse column. A polynomial
geometric sum represents the inverse through weight a+k-1. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g : RTree → R}

theorem inv_identity (n : ℕ) (x : RTree) : Agree n (invPoly n x*x.Q) 1 := by
  apply (precision n).eq.mp
  rw [map_mul,map_one,(precision n).inverse,revQ,
    Ring.inverse_mul_cancel _ ((precision n).attach x)]

theorem inv_const (hn : 0 < n) (x : RTree) : layer (invPoly n x) 0 = 1 := by
  have h := inv_identity n x 0 hn
  rw [layer_mul_zero_index,(bounds x).2,mul_one] at h
  rw [h];simp [layer]

theorem inv_agree (ha : Agree k x.Q y.Q) (hn : k ≤ n) : Agree k (invPoly n x) (invPoly n y) := by
  apply (precision k).eq.mp
  rw [(precision k).long_inverse hn,(precision k).long_inverse hn,revQ,revQ,
    (precision k).eq.mpr ha]

theorem bracket_congr (he : ∀ x ∈ l+h, f x = g x) : bracket l h f = bracket l h g := by
  rw [bracket,bracket,
    Multiset.map_congr (f := f) (g := g) (s := l) rfl
      (fun z hz => he z (Multiset.mem_add.mpr (.inl hz))),
    Multiset.map_congr (f := f) (g := g) (s := h) rfl
      (fun z hz => he z (Multiset.mem_add.mpr (.inr hz)))]

theorem bracket_scale (l h : Multiset RTree) (f : RTree → R) (A : R) :
    bracket l h (fun x => A*f x) = A*bracket l h f := by
  rw [bracket,bracket,scalar_sum,scalar_sum,mul_sub]

theorem bracket_add (l h : Multiset RTree) (f g : RTree → R) :
    bracket l h (fun x => f x + g x) = bracket l h f + bracket l h g := by
  simp only [bracket,Multiset.sum_map_add]
  ring

theorem bracket_sub (l h : Multiset RTree) (f g : RTree → R) :
    bracket l h (fun x => f x - g x) = bracket l h f - bracket l h g := by
  simp only [bracket,Multiset.sum_map_sub]
  ring

namespace Unmatched
variable (w : Unmatched a 3 s k l h u)
include w

theorem log_mark (hr : earlierIndex k s ≤ r) (ha : 2*r < a) :
    Agree (a+k) (bracket l h (fun x => slope (a-r) x * invPoly (a+k) x)) 0 := by
  have hs := w.smaller_lt
  have hk := w.short
  unfold earlierIndex at hr
  have hc : Clear (a-r) u u := by
    intro z hz
    have hzu : z ∈ u := (Multiset.mem_add.mp hz).elim id id
    have ht := order_le_total hzu
    rw [w.totL] at ht
    omega
  rw [bracket,agree_sub]
  apply (precision (a+k)).pull
  refine ((precision (a+k)).m1 w.toPair hc (by omega)).congr ?_
  intro x _
  rw [map_mul,(precision (a+k)).inverse]

theorem inverse_sum : Agree (a+k) (bracket l h (invPoly (a+k))) 0 := by
  let r := earlierIndex k s
  have hr : r < k := by unfold r earlierIndex; have := w.smaller_lt; omega
  have hr' : 2*r < a := by have := w.short;omega
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hu : layer (slope (a-r) x) 0 = 1 := by
    rw [slope_at_zero (w.maximal x hx') hr',bit,ite_eq_left (w.earlier_present hx'),scalar,map_one]
  have he := w.log_mark le_rfl hr'
  rw [bracket_congr (g := fun z => slope (a-r) x * invPoly (a+k) z)
    (l := l) (h := h) (f := fun z => slope (a-r) z * invPoly (a+k) z)
    (fun z hz => congrArg (· * invPoly (a+k) z)
      (w.failure.before.marks r (by omega) z hz x hx')),bracket_scale,mul_comm] at he
  apply Agree.cancel (H := slope (a-r) x)
  · rwa [zero_mul]
  exact ⟨fun _ hi => by omega,by rw [hu];exact one_ne_zero⟩

theorem inverse_theta :
    Agree (a+k) (bracket l h (fun z => label k z * invPoly (a+k) z)) 0 := by
  obtain ⟨B,hB⟩ := w.common_slope
  have he := w.log_mark (show earlierIndex k s ≤ k by unfold earlierIndex;omega) w.short
  have hh := he.sub (w.inverse_sum.vanish_right B)
  rw [sub_zero,← bracket_scale,← bracket_sub] at hh
  rw [← bracket_congr (l := l) (h := h)
    (f := fun z => slope (a-k) z * invPoly (a+k) z - B * invPoly (a+k) z)
    (g := fun z => label k z * invPoly (a+k) z) (fun z hz => by rw [hB _ hz];ring)]
  exact hh

end Unmatched
end StanleyM3.Pairing

