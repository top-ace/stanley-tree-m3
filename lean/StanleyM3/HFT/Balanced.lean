module
public import StanleyM3.HFT.MixedExclusion
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

theorem exclude [IsAlgClosed E] (d : Data π (2*j) j l m)
    (hn : ∀ x : RTree, x.order = 2*j → π x.U ≠ 0)
    (ha : Attained (2*j) j l m) (occ : ∃ x ∈ l+m, x.order = 2*j) : False := by
  have hall : Every j l m := by
    intro x hx ho
    rcases shape x j with h|h
    · exact (with_plain d ha hx ho h).elim
    exact h
  obtain ⟨x,hx,ho⟩ := occ
  exact all_balanced d hall hx ho (all_no_line d hall hx ho (hn x ho))

end StanleyM3.HFT.Half

namespace StanleyM3.HFT
open Unused High
/-- Both kinds of maximal trees and all mixed matches at equality. -/
theorem balanced {f : R} {r j : ℕ} {s t : Multiset RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (hb : 2*j = r) (ha : Attained r j s t) : False := by
  subst r
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f (2*j)) (AlgebraicClosure (Kf f (2*j)))
  have d := from_bags hf b hs φ φ.injective
  exact Half.exclude d (fun y hy => (map_ne_zero_iff φ φ.injective).mpr (b.nonzero y hy)) ha b.occurs
end StanleyM3.HFT
