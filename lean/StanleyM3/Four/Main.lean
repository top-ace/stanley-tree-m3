module
public import StanleyM3.Four.Unmatched

/-! Section 7, Proposition four. Four-branch quadratic comparison
using only the short estimate at the old disjoint record. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Four
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint StanleyM3.Three

variable {a s c k i j n d b r z t e w : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a 4 s c k l h u v} {P : Record q} {strong : Bool}
variable {A B F G : R} {N : ℕ → R}

open HighCol (At)
namespace Scene
variable (H : Scene P strong e r z)
include H

theorem off_product (hx : x ∈ l+h) {L : Multiset RTree}
    (hh : ∀ y ∈ L, y ∈ l+h ∧ P.new e x ≠ P.new e y) :
    ∃ w F, w+2*L.card ≤ L.card*e ∧ Off a r F ∧
      At (array (marks a r) L x) w (p r^L.card*F) := by
  induction L using Multiset.induction_on with
  | empty =>
    refine ⟨0,1,by simp,⟨by rw [map_one];exact one_ne_zero,
      fun _ _ _ => MvPolynomial.pderiv_one⟩,?_⟩
    simp only [array,HighCol.cross,Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,
      pow_zero,mul_one]
    exact ⟨by simp,by simp⟩
  | @cons y L ih =>
    obtain ⟨hy,hne⟩ := hh y (Multiset.mem_cons_self ..)
    obtain ⟨n,F,_,hn,hF,h₁⟩ := H.off hx hy hne
    obtain ⟨w,G,hw,hG,h₂⟩ := ih (fun _ hy => hh _ (Multiset.mem_cons_of_mem hy))
    rw [Multiset.card_cons,Nat.add_mul L.card 1 e,one_mul]
    refine ⟨n+w,F*G,by omega,hF.mul hG,?_⟩
    rw [array,HighCol.cross_cons,pow_succ',mul_mul_mul_comm]
    exact h₁.mul h₂

theorem impossible : False := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  rcases H.alternative with ho|⟨he,hn⟩
  · obtain ⟨w,F,hw,hF,hh⟩ := H.off_product hx' (L := h)
      (fun y hy => ⟨by simp [hy],ho _ hx _ hy⟩)
    rw [q.lenR] at hw hh
    obtain ⟨N,D⟩ := H.panel (t := 4) (G := -F) hx (by decide)
      (by rw [mul_neg,neg_neg];exact hh)
    exact D.unmatched rfl hw hF.neg
  have hh : P.new e x ∈ h.map (P.new e) := by
    rw [← he]
    exact Multiset.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he'⟩ := Multiset.mem_map.mp hh
  obtain ⟨i,ht⟩ := cross_contact H.trail H.sep hx hy
  obtain ⟨F,hF,h₁⟩ := H.on ht he'
  obtain ⟨L,hL⟩ := Multiset.exists_cons_of_mem hy
  rw [he,congrArg (Multiset.map (P.new e)) hL,Multiset.map_cons,Multiset.nodup_cons] at hn
  have hcard : L.card = 3 := by
    have hl := q.lenR
    rw [hL,Multiset.card_cons] at hl
    omega
  have hoff (y') (hy' : y' ∈ L) : y' ∈ l+h ∧ P.new e x ≠ P.new e y' := by
    refine ⟨Multiset.mem_add.mpr (.inr ?_),fun h' => ?_⟩
    · rw [hL];exact Multiset.mem_cons_of_mem hy'
    exact hn.1 (Multiset.mem_map.mpr ⟨y',hy',(he'.trans h').symm⟩)
  obtain ⟨w,G,hw,hG,h₂⟩ := H.off_product hx' hoff
  rw [hcard] at hw h₂
  have h₃ : At (array (marks a r) h x) (i+w) (-(p r^3 * (-(F*G)))) := by
    rw [hL,array,HighCol.cross_cons,mul_neg,neg_neg,mul_left_comm]
    exact h₁.mul h₂
  obtain ⟨N,D⟩ := H.panel hx (by decide) h₃
  exact D.matched rfl (by have := ht.high;omega) (hF.combine hG H.band.prev H.band.ordered.ne')

end Scene

/-- The proposition with the short estimate as an explicit hypothesis.
The proposed next variation is taken inside the descendant and is
not assumed to lie below the global half-order cutoff. -/
theorem four (tr : Trail q strong P) (hd : P.disjoint) (hn : P.Next e)
    (hs : 4*P.b+s+1+k ≤ a+4*(P.d-2)) : 2*(P.b+e) < a := by
  by_contra! hb
  have H : Scene P strong e (a-(P.b+e)) (a-P.b) :=
    ⟨tr,hd,hn,hs,rfl,rfl,by omega⟩
  exact H.impossible

/-- Short estimate and the four-branch quadratic test together. -/
theorem room_four_step (tr : Trail q strong P) (hd : P.disjoint) (hn : P.Next e) :
    2*(P.b+e) < a :=
  four tr hd hn (short tr hd)

end StanleyM3.Four
