module
public import StanleyM3.Cross.Moment

/-! The first weight H of variation among the distinct paired remainders. -/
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

structure Opening (a m s c k w H : ℕ) (l h u v : Multiset RTree)
    (x y : Fin m → RTree) : Prop extends Mixed a m s c k l h u v where
  paired : Aligned k l h x y
  account' : Book a m s k l h u v (rate a k) w 1 0
  least : ∀ i j, i ≠ j → H ≤ contact k (x i) (x j)
  achieved : ∃ i j, i ≠ j ∧ H = contact k (x i) (x j)

structure Alternate (a m s c k w H : ℕ) (l h u v : Multiset RTree)
    (x y : Fin m → RTree) : Prop extends Opening a m s c k w H l h u v x y where
  different : Different k x y

theorem opening (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y) :
    ∃ w H, Opening a m s c k w H l h u v x y := by
  obtain ⟨w,b⟩ := q.account
  have hm := q.three
  let E := (univ : Finset (Fin m × Fin m)).filter (fun z => z.1 ≠ z.2)
  have hh (i j : Fin m) : (i,j) ∈ E ↔ i ≠ j := by simp [E]
  have he : E.Nonempty :=
    ⟨(⟨0,by omega⟩,⟨1,by omega⟩),(hh ..).mpr (by simp)⟩
  obtain ⟨⟨i,j⟩,he',hl⟩ := exists_min_image E (fun z => contact k (x z.1) (x z.2)) he
  exact ⟨w,contact k (x i) (x j),q,p₀,b,fun u v e => hl (u,v) ((hh ..).mpr e),
    i,j,(hh ..).mp he',rfl⟩

variable (g : Opening a m s c k w H l h u v x y)
include g

theorem Opening.hpos : 0 < H := by
  obtain ⟨i,j,hn,he⟩ := g.achieved
  rw [he]
  exact contact_pos (g.paired.unique.ne hn.symm)

theorem Opening.hlt : H < k := by
  obtain ⟨i,j,hn,he⟩ := g.achieved
  rw [he]
  exact g.contact_lt (by simp [g.paired.mem_left i]) (by simp [g.paired.mem_left j])
    (g.paired.unique.ne hn.symm)

theorem Opening.left_mem (i : Fin m) : x i ∈ l+h := by simp [g.paired.mem_left i]

theorem Opening.right_mem (i : Fin m) : y i ∈ l+h := by simp [g.paired.mem_right i]

theorem Opening.left_order (i : Fin m) : (x i).order = a := g.left _ (g.paired.mem_left i)

theorem Opening.right_order (i : Fin m) : (y i).order = a := g.right _ (g.paired.mem_right i)

theorem Opening.upper_index {z : RTree} (hz : z ∈ l+h) : ∃ i, kind k z = kind k (x i) := by
  rcases Multiset.mem_add.mp hz with h|h
  · obtain ⟨i,rfl⟩ := g.paired.cover_left h
    exact ⟨i,rfl⟩
  obtain ⟨i,rfl⟩ := g.paired.cover_right h
  exact ⟨i,g.paired.same i⟩

theorem Opening.gamma_low (i b : Fin m) (hj : j < H) : gamma k j (x i) = gamma k j (x b) := by
  by_cases hb : b=i
  · rw [hb]
  exact agree_sub.mp (gamma_start (k:=k) (x:=x b) (y:=x i) (g.paired.unique.ne (Ne.symm hb))).1 j (hj.trans_le (g.least b i hb))

theorem Opening.gamma_varies : ¬∀ i b, gamma k H (x i) = gamma k H (x b) := by
  obtain ⟨i,j,hn,he⟩ := g.achieved
  intro hh
  have hd := gamma_ne (k:=k) (x:=x i) (y:=x j) (g.paired.unique.ne hn.symm)
  rw [← he,hh j i,sub_self] at hd
  exact hd rfl

theorem Opening.initial_column : Column a k (a-k) H l h := by
  have hr := g.half
  have hk := g.positive
  refine ⟨by omega,by omega,g.hlt.le,?_⟩
  intro z hz t ht
  obtain ⟨i,hi⟩ := g.upper_index hz
  obtain ⟨b,hb⟩ := g.upper_index ht
  apply agree_sub.mp
  apply agree_zero.mpr
  intro j hj
  rw [g.slope_layer ht hz (hj.trans g.hlt),sub_eq_zero,gamma,gamma,hi,hb]
  exact g.gamma_low i b hj

theorem Opening.aw : w < a := (gap_strict g.toMixed g.paired g.account').trans g.gap_lt

theorem Opening.weights (i : Fin m) : rho (x i) (y i) + rowSum k x i = w :=
  row_sum g.toMixed g.paired g.account' i

end StanleyM3.Cross
