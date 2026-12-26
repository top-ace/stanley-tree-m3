module
public import StanleyM3.Cross.LateRoom

/-! The decreasing contact gives a first mismatch. The finite history records the intervening positions. -/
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

variable {g D : ℕ} {U : Fin m → RTree} {T : List RTree}
variable (p₀ : Pieces a m s c k w H J d e δ g D l h u v x y W P U T)

theorem Pieces.record (p₀ : Pieces a m s c k w H J d e δ g D l h u v x y W P U T) :
    Record a m s c k w H (J+δ) D (H-g) l h u v x y U (join x J T) :=
  p₀.assume_room p₀.site.strong_room

inductive History (a m s c k w H : ℕ) (l h u v : Multiset RTree) (x y : Fin m → RTree) :
    ℕ → ℕ → ℕ → (Fin m → RTree) → (Fin m → List RTree) → Prop
  | first {d : ℕ} {W : Fin m → RTree} {T : List RTree} (op : Opening a m s c k w H l h u v x y) (f : Frames a k d x y W T) :
      History a m s c k w H l h u v x y k d H W (fun _ => T)
  | next {J d e δ g D : ℕ} {W U : Fin m → RTree} {P : Fin m → List RTree} {T : List RTree} (h₀ : History a m s c k w H l h u v x y J d e W P)
      (f : Pieces a m s c k w H J d e δ g D l h u v x y W P U T) :
      History a m s c k w H l h u v x y (J+δ) D (H-g) U (join x J T)

theorem History.record (p₀ : History a m s c k w H l h u v x y J d e W P) :
    Record a m s c k w H J d e l h u v x y W P := by
  cases p₀ with
  | first op f => exact f.record op
  | next _ f => exact f.record

theorem Record.advance (q : Record a m s c k w H J d e l h u v x y W P) :
    (∃ δ,Mismatch a m s c k w H J d e δ l h u v x y W P) ∨
      ∃ δ g D U T,Pieces a m s c k w H J d e δ g D l h u v x y W P U T := by
  obtain ⟨n,hn,h₀⟩ := q.next_change
  by_cases ht : ∀ i,underneath J n (x i)=underneath J n (y i)
  · obtain ⟨g,hg⟩ := (Trial.mk hn h₀ ht).step
    exact .inr ⟨n,g,hg.pieces⟩
  push Not at ht
  exact .inl ⟨n,q,hn.distance,hn.short,hn.limit,hn.beyond,hn.half_next,h₀.prior,h₀.present,ht⟩

theorem History.firstwrong (p₀ : History a m s c k w H l h u v x y J d e W P) :
    ∃ J d e δ W P,History a m s c k w H l h u v x y J d e W P ∧
      Mismatch a m s c k w H J d e δ l h u v x y W P := by
  induction e using Nat.strong_induction_on generalizing J d W P with
  | ind e ih =>
    rcases p₀.record.advance with ⟨δ,hδ⟩|⟨δ,g,D,U,T,f⟩
    · exact ⟨J,d,e,δ,W,P,p₀,hδ⟩
    exact ih (H-g) (by have := f.gain;have := f.gain_bound;omega) (p₀.next f)

theorem Opening.firstwrong (op : Opening a m s c k w H l h u v x y) :
    ∃ J d e δ W P,History a m s c k w H l h u v x y J d e W P ∧
      Mismatch a m s c k w H J d e δ l h u v x y W P := by
  obtain ⟨d,W,T,f⟩ := op.frames
  exact (History.first op f).firstwrong

end StanleyM3.Cross
