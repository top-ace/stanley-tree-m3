module
public import StanleyM3.Three.Centered
public import StanleyM3.Disjoint.Tilt

/-! The selected row has two minimal contacts. The remaining two
rows have one minimal contact and one common contact. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}

open Finset

abbrev curves (P : Record q) (e : ℕ) (D : Deck 3 l h) := names P e D.left
abbrev distance (P : Record q) (e : ℕ) (D : Deck 3 l h) := Disjoint.reach (curves P e D)

theorem distance_self (P : Record q) (e : ℕ) (D : Deck 3 l h) (ι : Fin 3) :
    distance P e D ι ι = 0 := by simp [distance,Disjoint.reach]

theorem distance_symm (P : Record q) (e : ℕ) (D : Deck 3 l h) (ι κ : Fin 3) :
    distance P e D ι κ = distance P e D κ ι := by
  rw [distance,Disjoint.reach,Disjoint.reach,← neg_sub,natTrailingDegree_neg]

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem same_name (ι : Fin 3) : P.corrected e (D.right ι) = curves P e D ι :=
  T.same_type (T.index.left_all ι) (T.index.right_all ι) (T.index.paired ι)

theorem injective : Function.Injective (curves P e D) := by
  intro i j he
  exact T.index.unique ((T.next.label_iff T.trail T.room.outer (T.index.left_all j)
    (T.index.left_all i)).mp (congrArg curve he))

theorem distance_jump (hne : ι ≠ κ) :
    NewJump P e (D.left ι) (D.left κ) (distance P e D ι κ) := by
  obtain ⟨t,J⟩ := T.jump (T.index.left_all ι) (T.index.left_all κ) (T.index.unique.ne hne)
  rw [distance_symm,distance,Disjoint.reach,curves,names,names,order_at J.close J.hit]
  exact J

theorem short (ι κ : Fin 3) : distance P e D ι κ < e := by
  by_cases he : ι = κ
  · rw [he,distance_self];exact T.next.pos
  have := (T.distance_jump he).high
  omega

theorem distance_first (hne : ι ≠ 0) : distance P e D 0 ι = σ := by
  have J : NewJump P e (D.left 0) (D.right ι) σ := by
    fin_cases ι
    · exact (hne rfl).elim
    · exact T.lower
    exact T.upper
  rw [distance_symm,distance,Disjoint.reach,← T.same_name,curves,names,order_at J.close J.hit]

theorem total (ι : Fin 3) : w = b₀ ι + ∑ κ, distance P e D ι κ := by
  rw [T.order ι,sumDepth,listed_sum T.index.right]
  congr 1
  refine sum_congr rfl fun κ _ => ?_
  rw [depth_comm,Disjoint.depth,Record.label,Record.label,T.same_name,← curve_sub,curve_order]
  rfl

theorem center : w = b₀ 0 + 2*σ := by
  have hv := T.total 0
  rw [Fin.sum_univ_three,distance_self,T.distance_first (by decide : (1:Fin 3) ≠ 0),
    T.distance_first (by decide : (2:Fin 3) ≠ 0)] at hv
  omega

theorem side : w = b₀ 1 + σ + distance P e D 1 2 ∧ w = b₀ 2 + σ + distance P e D 1 2 := by
  have hv := T.total 1
  have hu := T.total 2
  rw [Fin.sum_univ_three,distance_self,distance_symm _ _ _ 1 0,
    T.distance_first (by decide : (1:Fin 3) ≠ 0)] at hv
  rw [Fin.sum_univ_three,distance_self,distance_symm _ _ _ 2 0,distance_symm _ _ _ 2 1,
    T.distance_first (by decide : (2:Fin 3) ≠ 0)] at hu
  omega

theorem error_bound (ι : Fin 3) : w < P.geo + (b₀ ι + σ) := by
  have := T.short 1 2
  have := T.next.bounded
  have := T.first.high
  have := T.center
  have := T.side
  fin_cases ι <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> omega

end TripleFrame

end StanleyM3.Three

