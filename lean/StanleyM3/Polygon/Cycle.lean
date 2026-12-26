module
public import StanleyM3.Polygon.Shape

/-! The initial oriented pair produces a circular order and a motion
realizing every cyclic translation. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m} {a b c t : ℚ}
variable {L M N : V →ₗ[ℚ] V}

variable {s : Shape} {π : Fin s.size ≃ Fin m}

open Fin.NatCast in
theorem Shape.cyclic (s : Shape) (P : Fin s.size → Prop) (h : P 0)
    (hs : ∀ i, P i → P (i+1)) (i : Fin s.size) : P i := by
  have he (j : ℕ) : P (j : Fin s.size) := by
    induction j with
    | zero => simpa using h
    | succ j ih => rw [Nat.cast_succ]; exact hs _ ih
  simpa using he i.val

structure Round (s : Shape) (A B : Fin m → V) (π : Fin s.size ≃ Fin m) : Prop where
  form : ∃ x y, det x y ≠ 0 ∧ ∀ i, A (π i) = s.vertex x y i
  turn : ∃ L, Motion A B L ∧ ∀ i, L (A (π i)) = A (π (i+1))

theorem Arc.enumerate (f : Arc A B x y s.angle L) : ∃ π, Round s A B π := by
  have h (i : Fin s.size) : ∃ j, A j = s.vertex x y i := by
    apply s.cyclic (fun i => ∃ j, A j = s.vertex x y i) _ _ i
    · rw [s.vertex_zero]; exact f.start
    rintro b ⟨j,hj⟩
    obtain ⟨k,hk⟩ := f.symm.first.at_point j
    exact ⟨k,hk.symm.trans (by rw [hj,s.rotate f.first f.next])⟩
  choose p hp using h
  have hi : Function.Injective p := by
    intro u v he
    apply s.injective f.apart
    rw [← hp,← hp,he]
  have hu (k : Fin m) : ∃ i, A k = s.vertex x y i := by
    rcases f.all k with he|he|he|he|⟨ht,he⟩
    · exact ⟨0,by rw [s.vertex_zero,he]⟩
    · exact ⟨1,by rw [s.vertex_one,he]⟩
    · exact ⟨0+s.half,by rw [s.opposite,s.vertex_zero,he]⟩
    · exact ⟨1+s.half,by rw [s.opposite,s.vertex_one,he]⟩
    cases s with
    | square => exact (zero_ne_one ht).elim
    | hexagon =>
      rcases he with he|he
      · exact ⟨5,he⟩
      exact ⟨2,he⟩
  have hs : Function.Surjective p := by
    intro k
    obtain ⟨i,hi⟩ := hu k
    exact ⟨i,f.inj ((hp i).trans hi.symm)⟩
  refine ⟨Equiv.ofBijective p ⟨hi,hs⟩,⟨x,y,f.apart,hp⟩,L,f.symm,?_⟩
  intro i
  change L (A (p i)) = A (p (i+1))
  rw [hp,hp,s.rotate f.first f.next]

theorem round (g : Orbit A B) : ∃ s : Shape, ∃ π, Round s A B π := by
  obtain ⟨x,y,t,L,hL⟩ := arc g
  rcases hL.angle with rfl|rfl
  · exact ⟨.square,Arc.enumerate (s := .square) hL⟩
  exact ⟨.hexagon,Arc.enumerate (s := .hexagon) hL⟩

theorem id_motion (A B : Fin m → V) : Motion A B (LinearMap.id : V →ₗ[ℚ] V) :=
  ⟨fun _ _ => rfl,⟨1,fun _ => rfl⟩,⟨1,fun _ => rfl⟩⟩

theorem Round.shift (g : Round s A B π) (b : Fin s.size) :
    ∃ L, Motion A B L ∧ ∀ i, L (A (π i)) = A (π (i+b)) := by
  obtain ⟨L,hL,h⟩ := g.turn
  apply s.cyclic (fun b => ∃ M, Motion A B M ∧ ∀ i, M (A (π i)) = A (π (i+b))) _ _ b
  · exact ⟨_,id_motion A B,fun _ => by rw [add_zero]; rfl⟩
  rintro u ⟨M,hM,hm⟩
  exact ⟨_,hL.comp hM,fun i => by rw [LinearMap.comp_apply,hm,h,add_assoc]⟩

theorem Round.opposite (g : Round s A B π) (i : Fin s.size) :
    A (π (i+s.half)) = -A (π i) := by
  obtain ⟨x,y,_,he⟩ := g.form
  rw [he,he,s.opposite]

end StanleyM3.Polygon
