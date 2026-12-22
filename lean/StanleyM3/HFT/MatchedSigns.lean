module
public import StanleyM3.HFT.LocalEdges
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable [CharZero E] {π : R →+* E} {x y z V W : RTree}
variable {s t : Multiset RTree}

structure Both (π : R →+* E) (n j : ℕ) (c β γ : lower π (j-1))
    (x V : RTree) (P Q : (lower π (j-1))[X]) : Prop where
  two : Two (x.D.map π) (π (p j)) n c P Q
  vertex : Vertex π n j c.val β.val γ.val x V
    (P.map (algebraMap (lower π (j-1)) E)) (Q.map (algebraMap (lower π (j-1)) E))

variable {c β γ : lower π (j-1)} {P Q : (lower π (j-1))[X]}

theorem Both.flip (h : Both π n j c β γ x V P Q) : Both π n j (-c) β γ x V Q P :=
  ⟨h.two.flip,h.vertex.flip⟩

theorem build_both (d : Data π (2*n) j s t) (hj : n < j)
    (hx : x ∈ s+t) (ho : x.order = 2*n) (h : WithChild j x z V)
    (hq : Quad (π (p j)) (π (translated (2*n) j x)) c β γ)
    (ht : Two (x.D.map π) (π (p j)) n c P Q) : Both π n j c β γ x V P Q := by
  have hs := short_of_max d.toSizes hx ho le_rfl
  have hb : 2*n < 2*j := by omega
  refine ⟨ht,hj,d.lt,ho,hs,⟨z,h⟩,?_⟩
  rw [← tree_curve π hs h ho hb] at ht
  have hf := form_map (independent_variable d.ind d.pos d.lt) hq ht
  have hv := upper_order h
  have hl : LowPoly j (V.D+C (theta j x)) :=
    LowPoly.add (cut_tree (by omega : V.order ≤ j-1)) (low_theta hs (by omega))
  dsimp only [partA,partB] at hf
  rw [coord_back π (low_A j x),coord_back π hl,Polynomial.map_add,Polynomial.map_C] at hf
  exact hf

variable [IsAlgClosed E]
theorem Both.partner (d : Data π (2*n) j s t)
    (hn : ∀ y ∈ s+t, y.order = 2*n → NonAffine π (2*n) j y)
    (all : ∀ y ∈ s+t, ∃ W P Q, Both π n j c β γ y W P Q)
    (hx : x ∈ s+t) (h : Both π n j c β γ x V P Q) :
    ∃ y ∈ s+t, ∃ W Q', x ≠ y ∧ Both π n j c β γ y W P Q' := by
  obtain ⟨a,ha,hp⟩ := first_root h.two
  have := h.vertex.hj
  have ht := (root_parameters d (by omega) hn hx h.vertex.order ha).1
  obtain ⟨y,hy,hne,ha'⟩ := root_partner d hx ha
  obtain ⟨W,P',Q',h'⟩ := all y hy
  obtain rfl := root_sign h'.two ha' ht hp h.two.lp
  exact ⟨y,hy,W,Q',hne,h'⟩

theorem paired_impossible (d : Data π (2*n) j s t)
    (hn : ∀ y ∈ s+t, y.order = 2*n → NonAffine π (2*n) j y)
    (all : ∀ y ∈ s+t, ∃ W P Q, Both π n j c β γ y W P Q)
    (hx : x ∈ s+t) : False := by
  obtain ⟨V,P,Q,h⟩ := all x hx
  obtain ⟨y,hy,W,Q',hne,h'⟩ := Both.partner d hn all hx h
  have all' : ∀ y ∈ s+t, ∃ W P Q, Both π n j (-c) β γ y W P Q := by
    intro y hy
    obtain ⟨W,P,Q,g⟩ := all y hy
    exact ⟨W,Q,P,g.flip⟩
  obtain ⟨z,hz,V',Y,hxz,g⟩ := Both.partner d hn all' hx h.flip
  obtain ⟨z',hz',W',Z,hyz,g'⟩ := Both.partner d hn all' hy h'.flip
  exact three_edges d.ind
    ⟨h.vertex,h'.vertex,hne,common d x hx h.vertex.order y hy h'.vertex.order⟩
    ⟨h.flip.vertex,g.vertex,hxz,common d x hx h.vertex.order z hz g.vertex.order⟩
    ⟨h'.flip.vertex,g'.vertex,hyz,common d y hy h'.vertex.order z' hz' g'.vertex.order⟩
end StanleyM3.HFT.Eliminate
