module
public import StanleyM3.HFT.MatchedSigns
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable [CharZero E] {π : R →+* E} {x y z V W : RTree}
variable {s t : Multiset RTree}

theorem no_family [IsAlgClosed E] (d : Data π r j s t) (hb : r < 2*j)
    (hn : ∀ y ∈ s+t, y.order = r → NonAffine π r j y)
    (occ : ∃ x ∈ s+t, x.order = r) (hr : Reflected π r j s t) : False := by
  obtain ⟨n,c,β,γ,rfl,hj,_,all⟩ := hr
  obtain ⟨x,hx,_⟩ := occ
  apply paired_impossible (c := c) (β := β) (γ := γ) d hn _ hx
  intro y hy
  obtain ⟨ho,hq,P,Q,ht⟩ := all y hy
  obtain ⟨z,V,h⟩ := child_exists d hb hy ho (hn _ hy ho)
  exact ⟨V,P,Q,build_both d hj hy ho h hq ht⟩
end StanleyM3.HFT.Eliminate

namespace StanleyM3.HFT
open High Unused Eliminate

theorem noquad {f : R} {r j : ℕ} {s t : Multiset RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (hb : r < 2*j) (ha : Attained r j s t) : False := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  have d := from_bags hf b hs φ φ.injective
  exact no_family d hb (fun x hx ho => (noaffine hf b hs hb ha x hx ho).1)
    b.occurs (reflection hf b hs hb ha)
end StanleyM3.HFT
