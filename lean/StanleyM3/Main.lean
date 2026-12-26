module
public import StanleyM3.M3.Branches
public import StanleyM3.NW.Ordinary
public import StanleyM3.Cross.Beta
public import StanleyM3.Many.Main
public import StanleyM3.Disjoint.FourOrMore
public import StanleyM3.Three.Main

/-! ## Reconstruction from the chromatic symmetric function

The only split-size hypothesis concerns the first graph. The vertices of
the two finite trees may have different types, and no roots are specified. -/
@[expose] public section
noncomputable section
namespace StanleyM3
open SimpleGraph
open scoped Classical

variable {a m s c k : ℕ} {l h u v : Multiset RTree}

theorem Cross.Mixed.impossible (q : Cross.Mixed a m s c k l h u v) : False :=
  Cross.beta_mixed q fun p hm => Many.impossible p hm

theorem Disjoint.Alpha.impossible (q : Disjoint.Alpha a m s c k l h u v) : False := by
  rcases q.three.eq_or_lt with hm|hm
  · exact Three.three q hm.symm
  exact Disjoint.four_or_more q hm

/-- A first failure is either shared, mixed, or disjoint. The shared case
is already eliminated by the first-failure partition. -/
theorem M3.Comparison.impossible (q : M3.Comparison a m s c l h u v) : False := by
  obtain ⟨k,_,_,hb⟩ := q.branches
  exact hb.elim Cross.Mixed.impossible Disjoint.Alpha.impossible

variable {V W : Type} [Fintype V] [Fintype W] {T : SimpleGraph V} {T' : SimpleGraph W}

/-- A finite tree with at least three edges of maximum smaller-component
size is determined among all finite trees by its chromatic symmetric function. -/
theorem reconstruct_of_X_eq (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T)
    (hX : NW.X T = NW.X T') : Nonempty (T ≃g T') := by
  by_contra hn
  obtain ⟨_,_,_,_,h⟩ := M3.reduce_graphs hT hT' hm hX hn
  exact h.impossible

/-- Equivalently, the cut polynomial suffices. -/
theorem reconstruct_of_cutU_eq (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T)
    (hU : Cuts.cutU T = Cuts.cutU T') : Nonempty (T ≃g T') :=
  reconstruct_of_X_eq hT hT' hm ((NW.X_eq_iff_cutU_eq hT hT').mpr hU)

/-- Main theorem, using the formal series over positive-integer colourings. -/
theorem main_theorem (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T)
    (hX : NW.ordinaryX T = NW.ordinaryX T') : Nonempty (T ≃g T') :=
  reconstruct_of_X_eq hT hT' hm (NW.ordinaryX_eq_iff_X_eq.mp hX)

theorem ordinaryX_eq_iff_iso (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T) :
    NW.ordinaryX T = NW.ordinaryX T' ↔ Nonempty (T ≃g T') :=
  ⟨main_theorem hT hT' hm,fun ⟨f⟩ => NW.ordinaryX_eq_of_iso f⟩

theorem cutU_eq_iff_iso (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T) :
    Cuts.cutU T = Cuts.cutU T' ↔ Nonempty (T ≃g T') :=
  (NW.ordinaryX_eq_iff_cutU_eq hT hT').symm.trans (ordinaryX_eq_iff_iso hT hT' hm)


/-- A statement of the hypothesis as a comparison between actual edges. -/
def maximizingEdges (T : SimpleGraph V) : Finset (Sym2 V) :=
  T.edgeFinset.filter fun e => ∀ b ∈ T.edgeFinset, Centroid.split T b ≤ Centroid.split T e

theorem card_maximizingEdges (T : SimpleGraph V) : (maximizingEdges T).card = Centroid.m T := by
  rw [Centroid.m,Centroid.count_splits,maximizingEdges]
  congr 1
  refine Finset.filter_congr fun e he => ⟨fun h => le_antisymm ?_
    (Centroid.split_le (mem_edgeFinset.mp he)),fun h b hb => ?_⟩
  · apply Multiset.sup_le.mpr
    intro n hn
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hn
    exact h b (Finset.mem_val.mp hb)
  exact (Centroid.split_le (mem_edgeFinset.mp hb)).trans_eq h

theorem reconstruct_of_three_maximizers (hT : T.IsTree) (hT' : T'.IsTree)
    (hm : 3 ≤ (maximizingEdges T).card)
    (hX : NW.ordinaryX T = NW.ordinaryX T') : Nonempty (T ≃g T') :=
  main_theorem hT hT' ((card_maximizingEdges T) ▸ hm) hX

end StanleyM3
