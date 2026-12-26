module
public import StanleyM3.Cross.Below

/-! First non-common position inside the descendant. The table again
forces presence. Its column is an ordinary profile difference times a
single common unit to the full order of the new upper trees. -/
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
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

structure Change (l h : Multiset RTree) (k j : ℕ) : Prop where
  positive : 0 < j
  prior : Known l h k (j-1)
  present : ∀ z ∈ l+h, Present (lower z k) j
  varying : ¬Common (l+h) (underneath k j)

theorem Alternate.next (g : Alternate a m s c k w H l h u v x y)
    (hc : ¬Known l h k H) : ∃ j ≤ H, Change l h k j := by
  have he : ∃ j, j ≤ H ∧ 0 < j ∧ ¬Common (l+h) (fun z => code (lower z k) j) := by
    by_contra! hall
    apply hc
    intro z hz z' hz'
    apply (sameThrough_iff ((g.low_order hz).trans (g.low_order hz').symm)).mpr
    intro j hj hp
    exact hall j hj hp z hz z' hz'
  let j := Nat.find he
  obtain ⟨hj,hp,hn⟩ := Nat.find_spec he
  change j ≤ H at hj
  change 0 < j at hp
  have h₀ : 2*(k+j)<a := by have := g.short;have := g.triple;omega
  have hh (z) (hz : z ∈ l+h) : Present (lower z k) j := by
    by_contra hn'
    have h₁ (y) (hy : y ∈ l+h) : ¬Present (lower y k) j :=
      mt (g.lower_present h₀ hy hz).mp hn'
    apply hn
    intro u hu v hv
    exact code_eq_iff.mpr ⟨iff_of_false (h₁ _ hu) (h₁ _ hv),fun h => (h₁ _ hu h).elim⟩
  refine ⟨j,hj,hp,?_,hh,?_⟩
  · intro z hz z' hz'
    apply (sameThrough_iff ((g.low_order hz).trans (g.low_order hz').symm)).mpr
    intro i hi hp'
    apply (show Common (l+h) (fun z => code (lower z k) i) by
      by_contra ha
      exact Nat.find_min he (show i < j by omega) ⟨by omega,hp',ha⟩) z hz z' hz'
  intro heq
  exact hn (fun z hz z' hz' => code_eq_iff.mpr
    ⟨iff_of_true (hh z hz) (hh z' hz'),fun _ => heq z hz z' hz'⟩)

theorem Alternate.free_column (g : Alternate a m s c k w H l h u v x y)
    (hj : j ≤ H) : Column a k (a-k-j) 0 l h := by
  have hh := g.short
  have hk := g.triple
  have hp := g.positive
  exact ⟨by omega,by omega,Nat.zero_le _,fun _ _ _ _ _ h => by omega⟩

theorem Change.order (e : Change l h k j) (hz : z ∈ l+h) : (underneath k j z).order = j :=
  (e.present z hz).upper_order e.positive

theorem Change.ne (e : Change l h k j) (hk : k+j < a) : a-k-j ≠ a-k := by
  have := e.positive;omega

theorem Frames.transfer_diff (f : Frames a k d x y W P)
    (g : Opening a m s c k w H l h u v x y)
    (e : Change l h k j) (hj : j ≤ H) {z₀ : RTree}
    (hz₀ : z₀ ∈ l+h) (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree j (slope (a-k-j) z - slope (a-k-j) z')
      (((underneath k j z).P-(underneath k j z').P)*product z₀ k) := by
  have h (u) (hu : u ∈ l+h) : Agree j (slope (a-k-j) u) (product z₀ k * E (lower u k) j) :=
    ((f.transfer g hu (g.deep hj).1).mono (by omega)).trans
      (((f.trunks g hu hz₀).mono hj).mul (Agree.refl _ _))
  have he := (h z hz).sub (h z' hz')
  rw [← mul_sub,mul_comm] at he
  exact he.trans ((f.low_piece g hz hz' hj e.positive e.prior (e.present z hz)
    (e.present z' hz')).mul (Agree.refl _ _))

end StanleyM3.Cross
