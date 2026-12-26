module
public import StanleyM3.Pairing.ResidualLine

/-! All middle terms except the central one vanish. That remaining
square contradicts the square forced by the two missing marks. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t : ℕ}

namespace Missing
variable (w : Missing a s k j b t k l h u)
include w

theorem central_square (D : Deck 3 l h) :
    form Fr 3 (D.col (label j)) (D.col (label j)) = -2*emb (labelDelta k l h) := by
  have hj := w.boundary
  have hk := w.later
  have he := w.orthsum D
  rw [sum_eq_single_of_mem (j-k) (mem_Ico.mpr (by omega)),show k+(j-k)=j by omega,
    show k+(k-(j-k))=j by omega] at he
  · exact he
  intro r hr hn
  obtain ⟨hr₁,hr₂⟩ := mem_Ico.mp hr
  by_cases h : k+r < j
  · exact orth_line (w.label_sum_zero D (by omega)) (w.label_form_zero D (by omega))
      (w.label_line D h)
  rw [form_symm]
  exact orth_line (w.label_sum_zero D (by omega)) (w.label_form_zero D (by omega))
    (w.label_line D (by omega))

theorem impossible : False := by
  obtain ⟨D⟩ := has_deck w.toPair
  have he := w.square_top D
  rw [w.square_transfer D,w.central_square D] at he
  apply mul_ne_zero (by norm_num : (5:Fr) ≠ 0) (emb_ne w.nonzero)
  linear_combination -he

end Missing

/-- When the failed common mark is absent, a mismatch of labels
would force exactly three branches and an impossible central square. -/
theorem pairmissing (g : Gamma a m s k l h u) (ht : Table (l+h) a)
    (hx : x ∈ l+h) (hp : ¬ Present x k) : l.map (label k) = h.map (label k) := by
  by_contra he
  have hm := (Unmatched.mk g he).three_of_missing hx hp
  subst m
  obtain ⟨j,b,t,w⟩ := (Unmatched.mk g he).defect ht
  have hw : Missing a s k j b t (min k t) l h u :=
    ⟨w,fun y hy => mt (code_eq_iff.mp (g.common x hx y hy)).1.mpr hp,rfl⟩
  have hn := hw.full
  rw [hn] at hw
  exact hw.impossible

theorem Gamma.matched (g : Gamma a m s k l h u) (ht : Table (l+h) a) :
    l.map (label k) = h.map (label k) := by
  obtain ⟨x,hx⟩ := g.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  by_cases hp : Present x k
  · exact pairpresent g ht hx' hp
  exact pairmissing g ht hx' hp

end StanleyM3.Pairing

