module
public import StanleyM3.Shared.Upper
public import StanleyM3.Pairing.LabelPencil
@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Direction Op Low label)
open StanleyM3.Path
open scoped Classical

theorem Loss.minus {D D' : Op} (h : Loss d D) (h' : Loss d D') : Loss d (D-D') := by
  intro n F hn
  rw [LinearMap.sub_apply]
  simpa only [sub_zero] using (h hn).sub (h' hn)

theorem loss_atom (ha : Agree i A 0) (hi : j ≤ d+i) : Loss d (A • Pairing.part j) := by
  intro n F hn
  rw [LinearMap.smul_apply,smul_eq_mul,Pairing.part_apply]
  have h := hn.pd j
  rw [map_zero] at h
  exact (ha.vanish_mul h).mono (by omega)

theorem low_slope (hx : x.order = a) (hi : i ≤ j) :
    Low j (slope (a-i) x) :=
  Pairing.low_degree ((slope_bound hx _).trans (by omega))

theorem short_slope (hx : x.order = a) (hh : 2*k < a)
    (hw : ∀ d, d ≤ k → Present x d → d ≤ b) :
    Agree (k-b) (slope (a-k) x) 0 := by
  rw [slope,← E_eq hx,marked_lower x (by omega)]
  refine Agree.vanish_add (fun i hi => (upper_low x (by omega : i < k)).trans
    (by simp [layer])) (agree_sum_zero fun i hi => ?_)
  rw [Path.piece]
  split
  · next h =>
      have hh := hw i (Finset.mem_Icc.mp hi).2 h
      apply Agree.vanish_right
      intro r hr
      exact (upper_low _ (by omega : r < k-i)).trans (by simp [layer])
  exact Agree.refl _ _

namespace Data
variable (g : Data a m s k l h u)
include g

theorem prior_window (hi : i < k) (hp : Present g.base i)
    (hh : Agree b (slope (a-k) g.base) 0) (he : i+b ≤ k) : Window g (k-(i+b)) := by
  have h₁ := g.short
  have h₂ := g.left _ g.mem
  let A := slope (a-i) g.base
  let B := slope (a-k) g.base
  let D : Op := A • Pairing.part (a-k)-B • Pairing.part (a-i)
  let w := g.stage le_rfl g.short g.upper
  refine ⟨k,Pairing.price a k 0,D,A,a-(i+b),?_,by omega,?_,by omega,?_,?_⟩
  · exact ((w.free le_rfl (.inr rfl)).scale (low_slope h₂ hi.le)).sub
      ((w.free hi.le (.inr rfl)).scale (low_slope h₂ le_rfl))
  · exact (loss_atom (A:=A) (i:=0) (fun _ hz => by omega) (by omega)).minus
      (loss_atom hh (by omega))
  · rw [show A = _ from rfl,Pairing.slope_at_zero h₂ (by omega),Pairing.bit,ite_eq_left hp]
    simp [Pairing.scalar]
  intro y hy
  have hx : g.base ∈ l+h := by simp [g.mem]
  have h₃ : slope (a-i) y = A := g.failure.before.marks i (by omega) y hy _ hx
  have h₄ := Pairing.slope_difference g.toPair g.failure g.common hx hy
  rw [show D = _ from rfl,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul]
  change A*slope (a-k) y-B*slope (a-i) y = _
  rw [h₃,← h₄,mul_sub,mul_comm B]

theorem window : Window g k := by
  simpa using g.prior_window (i:=0) (b:=0) g.positive (present_zero _)
    (fun _ hz => by omega) (by omega)

theorem missing (hn : ¬ Present g.base k) : Window g 0 := by
  let T := (Finset.range k).filter (Present g.base)
  have he : T.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr g.positive,present_zero _⟩⟩
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp (T.max'_mem he)
  have hlt := Finset.mem_range.mp hi
  have hh : ∀ d, d ≤ k → Present g.base d → d ≤ T.max' he := by
    intro d hd hd'
    exact T.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (hd.lt_of_ne (fun e => hn (e ▸ hd'))),hd'⟩)
  have hw := g.prior_window hlt hp (short_slope (g.left _ g.mem) g.short hh) (by omega)
  rwa [show k-(T.max' he+(k-T.max' he))=0 by omega] at hw

end Data

end StanleyM3.Shared
