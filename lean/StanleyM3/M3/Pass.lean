module
public import StanleyM3.M3.Boundary
public import StanleyM3.Connected.Direct
@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv)

variable (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
  (hr : r < a) (he : u ≠ v)
include q hp hr he

theorem Prepared.advance_regular (hg : Regular r l h) :
    Common (l+h) (fun x => layer x.P (a-r)) ∧ Common (l+h) (slope r) := by
  have hc : Clear r u v := Connected.small_below q hp
  have hv : Common (l+h) (fun x => layer x.P (a-r)) := by
    apply q.cross_common
    intro x hx y hy
    let b := fun z => if rho x z = a-r then 1 else 0
    have hh := Tangent.product (s:=h) (f:=fun z => tailQ z-tailQ x) (n:=rho x) (b:=b)
      (r:=r) (fun z hz => hg.tangent hr q hp hx hz)
    rw [q.row_sum hx] at hh
    have hz := hh.zero (q.genuine hx) (hp.boundary q hr hc he hg hx)
    have h₀ := starts (sub_ne_zero.mpr (show y.P ≠ x.P from
      fun e => q.separate hx hy (P_injective e.symm)))
    rcases (q.row_min hx hy hp.layers).eq_or_lt with e|e
    · obtain ⟨w,ew⟩ := Multiset.exists_cons_of_mem hy
      rw [ew,Multiset.map_cons,Multiset.sum_cons,show b y=1 by simp [b,e]] at hz
      omega
    exact (agree_sub.mp h₀.1 (a-r) e).symm
  refine ⟨hv,q.cross_common ?_⟩
  intro x hx y hy
  symm
  rw [← sub_eq_zero,hg.diff hr q hp hx hy]
  rw [show layer (y.P-x.P) (a-r) = layer y.P (a-r) - layer x.P (a-r) by simp [layer]]
  exact sub_eq_zero.mpr (hv y (by simp [hy]) x (by simp [hx]))

theorem Prepared.pass (hs : r ≤ s ∨ 4 ≤ m ∨ Regular r l h) :
    Prepared a (r-1) l h u v := by
  have hc : Clear r u v := Connected.small_below q hp
  have hg : Regular r l h := by
    rcases hs with h|h|h
    · exact hp.regular q hr hc he (.inl h)
    · exact hp.regular q hr hc he (.inr h)
    exact h
  obtain ⟨h₁,h₂⟩ := hp.advance_regular q hr he hg
  refine ⟨fun x hx => Nat.le_sub_one_of_lt (hc x hx),?_,?_⟩
  · intro i hi
    by_cases e : i = a-r
    · rwa [e]
    exact hp.layers i (by omega)
  intro i hi
  by_cases e : i = a-r
  · rw [e,Nat.sub_sub_self hr.le]
    exact h₂
  exact hp.marked i (by omega)

end StanleyM3.M3
