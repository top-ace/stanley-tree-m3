module
public import StanleyM3.Direction.Mean

/-! The two-anchor residual is itself a tested direction. The
available original band permits a gain up to a+s+1-w plus the order
of the anchor difference. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Direction
open Finset Polynomial
open scoped Classical

open RTree M3 Interpolation
open Cross (Opening Controlled PairedMark heights top triangle)
open Pairing (Fr emb)
variable {a m s c k w H r g n : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j b p : Fin m}
variable {A B : R} {L U : Fin m → R}

variable (q : Opening a m s c k w H l h u v x y)
variable (hr : PairedMark a k r x y)
include q hr

theorem residual_dual (hp : p≠b) (hn : w+n ≤ s+heights k x p b+a+1) :
    Cross.Dual (w+n) (top a k x)
      (fun i => Cross.deltaQ x y i*triangle (top a k x) (Cross.col r x) b p i) := by
  let D := Cross.residual a k r x b p
  have hd : Cross.Joint a k x y D := hr.joint q b p
  have hb : D (x b).Q=0 :=
    (Cross.residual_triangle q.left_order b p b k r).trans (Cross.triangle_zero ..).1
  have hp' : D (x p).Q=0 :=
    (Cross.residual_triangle q.left_order b p p k r).trans (Cross.triangle_zero ..).2
  have hl := hr.low_delta q hp
  have ht := hd.raise q hb hp' hp hl (hr.attached q b p) hn
  have hv := hd.recover q hb hl ht hn
  have hw (i) : Agree n (D (x i).Q) 0 := by
    by_cases hi : i=b
    · subst i;rw [hb];exact Agree.refl _ _
    exact (ht i hi).mono (Nat.le_add_right ..)
  simpa only [D,Cross.residual_triangle q.left_order] using hd.dual q hv hw

theorem residual_fit (hp : p≠b) :
    ∃ Q : S[X],Q.natDegree<m ∧ ∀ i,
      image (triangle (top a k x) (Cross.col r x) b p i)=
      t Fr^(heights k x p b+(a+s+1-w))*Q.eval (nodesAt a k x b i) := by
  let N := heights k x p b+(a+s+1-w)
  let R₀ (i) := triangle (top a k x) (Cross.col r x) b p i
  have he := from_dual (residual_dual q hr hp
    (by unfold N;have := q.aw;omega : w+N≤s+heights k x p b+a+1)) b
  have hh : Tested (nodesAt a k x b) (fun i => weight x y i*image (R₀ i)) (t Fr^w*t Fr^N) := by
    simpa only [weight,nodesAt,R₀,map_mul,pow_add] using he
  exact interpolate b.pos (pow_ne_zero _ t_nonzero) (calibrated q b) (base_tests q b) hh

omit q in
theorem mean_eq (i : Fin m) : mean r x y i=image (Cross.col r x i) := by
  have h₂ : (2:S)≠0 := by
    intro h
    have he := congrArg (red Fr) h
    rw [map_ofNat,map_zero] at he
    exact two_ne_zero he
  apply mul_left_cancel₀ h₂
  rw [twice,raw,Cross.col,← hr.matched,map_add,two_mul]

end StanleyM3.Direction
