module
public import StanleyM3.Cross.PolarEdge

/-! Strictness at a paired step and distinctness of its new upper types. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)


structure Step (a m s c k w H J d e δ g : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin m → RTree) (P : Fin m → List RTree) : Prop
    extends Trial a m s c k w H J d e δ l h u v x y W P where
  gain : H-e<g
  gain_bound : g<H
  move : Controlled a k (a-J-δ) g x y
  contact : ∀ i t : Fin m,i ≠ t →
    Starts (heights k x i t-g) (slope (a-J-δ) (x i)-slope (a-J-δ) (x t))

theorem Trial.step (p₀ : Trial a m s c k w H J d e δ l h u v x y W P) :
    ∃ g,Step a m s c k w H J d e δ g l h u v x y W P := by
  obtain ⟨g,hg,hg',hc,ht⟩ := p₀.loss
  exact ⟨g,p₀,hg,hg',hc,ht⟩

variable {g : ℕ}
variable (p₀ : Step a m s c k w H J d e δ g l h u v x y W P)
include p₀

theorem Step.distinct (hi : i ≠ t) :
    underneath J δ (x i) ≠ underneath J δ (x t) := by
  intro he
  have hh := p₀.follows hi (p₀.extend (p₀.left_mem i) (p₀.left_mem t) he)
  have hv := p₀.gain_bound.trans_le (p₀.between hi).1
  have hg := p₀.gain
  exact (p₀.contact i t hi).2 (layers_agree (agree_sub.mpr hh) (by omega))

theorem Step.cutoff (hi : i ≠ t) : heights k x i t-g<δ := by
  by_contra! he
  exact p₀.distinct hi (p₀.identify (p₀.left_mem i) (p₀.left_mem t)
    ((p₀.move.bound i t hi).mono he))

theorem Step.strict (i : Fin m) : J+δ < orders x y i := by
  refine lt_of_le_of_ne (p₀.limit i) fun he => ?_
  have hk := p₀.endpoint
  have ht := p₀.distance
  have hg := p₀.gain
  have edge : Edge a m s c k w H (J+δ) g l h u v x y := by
    refine ⟨p₀.toOpening,by omega,p₀.next_half,by omega,p₀.gain_bound,p₀.limit,⟨i,he⟩,
      ?_,?_,?_⟩
    · rw [← Nat.sub_sub]
      exact p₀.move
    · rw [← Nat.sub_sub]
      exact p₀.contact
    intro t
    rw [shiftDelta,← Nat.sub_sub]
    exact p₀.matched t (p₀.pair t)
  obtain ⟨u,v,hu,_⟩ := p₀.achieved
  have hc := p₀.cutoff hu
  have hd := (p₀.between hu).1
  have hv := p₀.short_J
  exact edge.impossible (by omega)

theorem Step.paired_next (i : Fin m) :
    slope (a-J-δ) (x i)=slope (a-J-δ) (y i) :=
  p₀.matched_eq i (p₀.pair i) (p₀.strict i)

end StanleyM3.Cross
