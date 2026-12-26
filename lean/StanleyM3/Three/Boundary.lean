module
public import StanleyM3.Three.LastCompletion

/-! Both half-order boundary tests for three branches. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
namespace Frame
variable (H : Frame P e r z)
include H

theorem cross_one_side (C : Change P e σ)
    (hd : ∀ x ∈ l, ∀ y ∈ h, P.new e x ≠ P.new e y)
    (ho : TwoOther l h (newHead P e σ)) : 2*(P.b+e) < a := by
  by_contra! ha
  obtain ⟨x,w,G,N,V,L,hw⟩ := H.off_row C hd ho
  have := H.oldSize
  have := H.newSize
  have := H.room.outer
  have := P.size
  have := H.next.bounded
  have := P.geo_lt
  have := C.high
  have := C.pos
  have hz := V.no_base (fun i hi hi' _ => mem_Icc.mpr ⟨V.ordered.le.trans hi.le,hi'⟩)
    (by omega)
  have hv := H.off_room V C hz
  have ht := H.off_bound V L hz
  let i := a-(r+σ)
  have hi : r ≤ i := by unfold i;omega
  have hi' : i < a := by unfold i;omega
  have he : a = r+i+σ := by unfold i;omega
  let j := 3*a+s+1-(3*r+i+w)
  exact H.extra_forbidden V L hz hi hi' he (j := j) (by unfold j;omega)
    (by unfold j;omega) (by unfold j;omega)

theorem threecross (hd : ∀ x ∈ l, ∀ y ∈ h, P.new e x ≠ P.new e y) :
    2*(P.b+e) < a := by
  obtain ⟨σ,C⟩ := H.change
  rcases two_other q.lenL q.lenR C.varies with ho|ho
  · exact H.cross_one_side C hd ho
  exact H.opposite.cross_one_side C.opposite (fun _ hy _ hx => (hd _ hx _ hy).symm) ho

omit H in
theorem on_lone (V : OnCase q r z (Icc r a) x w G N δ) (L : OnProduct a r z σ G)
    (hh : read z (N 0) ≠ 0) : 3*a+s+1 ≤ 2*r+2*z+w := by
  by_contra! ht
  have := V.lone_limit hh
  let i := 3*a+s+1-(2*r+z+w)
  have hi : z < i := by unfold i;omega
  have hi' : i ≤ a := by unfold i;omega
  exact hh (V.lone_forbidden (mem_Icc.mpr ⟨(V.ordered.trans hi).le,hi'⟩)
    (V.ordered.trans hi).ne' (L.old _ hi hi') (by unfold i;omega))

theorem threecrossmatch (hb : k < P.b) (he : l.map (P.new e) = h.map (P.new e)) :
    2*(P.b+e) < a := by
  by_contra! ha
  obtain ⟨σ,C⟩ := H.change
  obtain ⟨x,y,n,G,N,_,_,_,J,V,L,_⟩ := H.matched_row C he
  have := H.trail.segment
  have := C.high
  have := C.pos
  have := J.high
  have := H.trail.geo_lt
  have := H.next.bounded
  have := H.room.outer
  have := H.newSize
  have := H.oldSize
  have hs := H.late hb
  have hz : read z (N 0) = 0 := by
    by_contra hh
    have := on_lone V L hh
    omega
  have := H.on_room V C hz
  have := V.shifted_limit hz
  let i := 3*a+s+1-(2*r+2*z+(n+2*σ))
  have hi : r < i := by unfold i;omega
  have hi' : i ≤ a := by unfold i;omega
  have he' : 3*a+s+1=2*r+2*z+i+(n+2*σ) := by unfold i;omega
  exact V.forbidden (hs.trans V.ordered) hz (mem_Icc.mpr ⟨hi.le,hi'⟩) hi.ne' (hs.trans hi)
    (L.choices _ hi hi') (L.pair _ hi hi' (by omega))
    (H.root_choices (by simp [V.left]) hi.le) he'

end Frame

end StanleyM3.Three

