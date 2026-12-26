module
public import StanleyM3.Three.Cover

/-! The coefficient of weight r in the square of the corrected
column isolates the third moment. The control range is n=min(d-r,r). -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {U T Z : Seq}

structure TestData (k r n : ℕ) (U T Z : Seq) : Prop where
  pos : 0 < n
  width : n ≤ r
  room : r < k
  vary : Nonconstant (Z 0)
  balU : Balanced k U
  balT : Balanced k T
  balZ : Balanced k Z
  UU : Paired k U U
  UT : Paired k U T
  TT : Paired k T T
  ZU : Paired k Z U
  ZT : Paired k Z T
  ZZ : Paired k Z Z
  early : ∀ i < n, Z i ∈ affineLine (Z 0)
  controlled : ∀ W, Contains W (Z 0) U T n →
    (∀ i < r, Z i ∈ W) ∧ Z r - Z 0 ^ 2 ∈ W
  long : 2*n ≤ r → ∀ i < 2*n, U i ∈ perpendicular (Z 0)

namespace TestData
variable (w : TestData k r n U T Z)
include w

theorem n_le : n ≤ k := w.width.trans w.room.le
theorem positive : 0 < r := w.pos.trans_le w.width
theorem nonempty : 0 < k := w.positive.trans w.room

theorem first : contrast Fr 3 (Z 0) = 0 := w.balZ 0 w.nonempty
theorem second : form Fr 3 (Z 0) (Z 0) = 0 := paired_at w.ZZ w.nonempty
theorem self : Z 0 ∈ perpendicular (Z 0) := mem_perpendicular.mpr ⟨w.first,w.second⟩

theorem extra (hi : i < n) : T i ∈ perpendicular (Z 0) :=
  first_perp w.balT w.ZT w.early w.n_le hi

theorem short : Contains (perpendicular (Z 0)) (Z 0) U T n :=
  ⟨perp_base w.first,w.self,w.extra w.pos,
    fun _ hi => first_perp w.balU w.ZU w.early w.n_le hi⟩

theorem middle_zero (hi : 0 < i) (hj : 0 < j) (he : i+j = r) :
    form Fr 3 (Z i) (Z j) = 0 := by
  by_cases hh : 2*n ≤ r
  · obtain ⟨W,hW,hc⟩ := isotropic_cover w.vary w.pos (hh.trans w.room.le)
      w.UU w.UT w.TT w.self (w.long hh) (fun _ hi => w.extra hi)
    exact hW _ ((w.controlled W hc).1 _ (by omega)) _ ((w.controlled W hc).1 _ (by omega))
  have hp := (w.controlled _ w.short).1
  by_cases hl : i < n
  · exact perp_pair (w.early i hl) (hp j (by omega))
  rw [form_symm]
  exact perp_pair (w.early j (by omega)) (hp i (by omega))

theorem last : form Fr 3 (Z 0) (Z r) = 0 := by
  have he := w.ZZ r w.room
  rw [← add_sum_erase _ _ (show (0,r) ∈ antidiagonal r by simp),
    sum_eq_single_of_mem (r,0) (by simp [w.positive.ne'])] at he
  · change form Fr 3 (Z 0) (Z r) + form Fr 3 (Z r) (Z 0) = 0 at he
    rw [form_symm (Z r),← two_mul] at he
    exact (mul_eq_zero.mp he).resolve_left two_ne_zero
  rintro ⟨i,j⟩ h hne
  simp only [mem_erase,mem_antidiagonal,ne_eq,Prod.mk.injEq] at h hne
  exact w.middle_zero (by omega) (by omega) h.2

theorem cubic : contrast Fr 3 (Z 0 ^ 3) = 0 := by
  have he := (mem_perpendicular.mp (w.controlled _ w.short).2).2
  rw [map_sub,w.last,zero_sub,neg_eq_zero,form_apply,← pow_succ'] at he
  exact he

theorem matched (D : Deck 3 l h) {f : RTree → R} (he : Z 0 = D.col f) :
    l.map f = h.map f := by
  apply all_powers D
  intro j hj
  apply emb_injective
  rw [← D.contrast_col,map_zero,show D.col (fun z => f z ^ j) = D.col f ^ j from
    map_pow D.col f j,← he]
  interval_cases j
  · rw [pow_zero,contrast_one]
  · rw [pow_one,w.first]
  · rw [sq];exact w.second
  exact w.cubic

end TestData
end StanleyM3.Three

