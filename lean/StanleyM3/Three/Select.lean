module
public import StanleyM3.Three.TermProducts

/-! Selecting the useful row. In a matched triple the unselected
opposite occurrence carries the matching type. -/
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

theorem off_row (C : Change P e σ)
    (hd : ∀ x ∈ l, ∀ y ∈ h, P.new e x ≠ P.new e y)
    (ho : TwoOther l h (newHead P e σ)) :
    ∃ x w G N, OffCase q r z (Icc r a) x w G N (clearMarks G) ∧
      OffProduct a r z σ G ∧ w+2 ≤ 2*σ+e := by
  obtain ⟨x,hx,y₁,y₂,y₃,ht,h₁,h₂⟩ := ho
  have hx' : x ∈ l+h := by simp [hx]
  have hy : y₃ ∈ h := by simp [ht]
  obtain ⟨n,J⟩ := H.jump hx' (by simp [hy]) (hd _ hx _ hy)
  obtain ⟨A,hA,hA'⟩ := H.off_term (C.jump hx' (by simp [ht]) h₁)
  obtain ⟨B,hB,hB'⟩ := H.off_term (C.jump hx' (by simp [ht]) h₂)
  obtain ⟨F,hF,hF'⟩ := H.off_term J
  let G := -(A*(B*F))
  have hG : OffProduct a r z σ G :=
    off_product H.band.high H.band.ordered hA hB hF (C.le J)
  have hR : Front q r z (Icc r a) x (n+2*σ) 3 G := by
    refine ⟨H.band,hx,by have := J.pos;omega,by decide,H.small,?_⟩
    rw [show -(p r^3*G) = p r*A*(p r*B*(p r*F)) by unfold G; ring]
    exact array_three ht hA' hB' hF'
  obtain ⟨N,hN⟩ := hR.strip
  refine ⟨x,n+2*σ,G,N,⟨hN,H.top,H.prev_lt,H.old_read hx',rfl,
    hG.old _ le_rfl H.prev_lt.le,hG.ne⟩,hG,?_⟩
  have := J.high
  omega

theorem matched_row (C : Change P e σ) (he : l.map (P.new e) = h.map (P.new e)) :
    ∃ x y n G N, x ∈ l ∧ y ∈ h ∧ P.new e y = P.new e x ∧ Touch P x y n ∧
      OnCase q r z (Icc r a) x (n+2*σ) G N (read z G) ∧ OnProduct a r z σ G ∧
      (∃ b d, h = b ::ₘ d ::ₘ y ::ₘ 0 ∧ NewJump P e x b σ ∧ NewJump P e x d σ) := by
  obtain ⟨x,hx,y₁,y₂,y,ht,h₁,h₂⟩ := H.choose_matched C he
  have hx' : x ∈ l+h := by simp [hx]
  have hy : y ∈ h := by simp [ht]
  have hs : P.new e y = P.new e x := by
    have hu : P.new e x ∈ h.map (P.new e) := he ▸ Multiset.mem_map_of_mem _ hx
    simp only [ht,Multiset.map_cons,Multiset.map_zero,Multiset.mem_cons,Multiset.notMem_zero,
      or_false] at hu
    rcases hu with hv|hv|hv
    · exact (h₁ (by rw [newHead,newHead,H.same_type (by simp [ht]) hx' hv])).elim
    · exact (h₂ (by rw [newHead,newHead,H.same_type (by simp [ht]) hx' hv])).elim
    exact hv.symm
  have h₁' := C.jump hx' (by simp [ht]) h₁
  have h₂' := C.jump hx' (by simp [ht]) h₂
  obtain ⟨n,J⟩ := cross_contact H.trail H.disjoint hx hy
  obtain ⟨A,hA,hA'⟩ := H.off_term h₁'
  obtain ⟨B,hB,hB'⟩ := H.off_term h₂'
  obtain ⟨F,hF,_,hF'⟩ := H.on_term J hs
  let G := -(A*(B*F))
  have hG : OnProduct a r z σ G :=
    on_product H.band.high H.band.ordered H.prev_lt hA hB hF
  have hR : Front q r z (Icc r a) x (n+2*σ) 2 G := by
    refine ⟨H.band,hx,by have := J.pos;omega,by decide,H.small,?_⟩
    rw [show -(p r^2*G) = p r*A*(p r*B*F) by unfold G;ring]
    exact array_three ht hA' hB' hF'
  obtain ⟨N,hN⟩ := hR.strip
  exact ⟨x,y,n,G,N,hx,hy,hs,J,⟨hN,H.top,H.prev_lt,H.old_read hx',hG.constant,rfl,
    hG.pair _ H.band.ordered H.prev_lt.le (by have := H.band.high;omega),hG.ne⟩,
    hG,y₁,y₂,ht,h₁',h₂'⟩

end Frame

end StanleyM3.Three

