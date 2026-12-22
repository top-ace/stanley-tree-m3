module
public import StanleyM3.Cuts.EdgeSubsets

@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

/-- Enumerate *deleted* edge sets. Each connected component occurs once
in the image of block, including isolated vertices. -/
def cutU (G : SimpleGraph V) : R :=
  ∑ S ∈ G.edgeFinset.powerset, mon (blocks (G.deleteEdges ↑S))

/-- The root component is omitted before taking the product. -/
def cutP (G : SimpleGraph V) (r : V) : R :=
  ∑ S ∈ G.edgeFinset.powerset, mon (others (G.deleteEdges ↑S) r)

variable {G : Model} {x : RTree}

theorem Realizes.cut_P (h : Realizes G x) : cutP (whole G) G.root = x.P :=
  (h.sum_subsets (fun g => mon (others g G.root))).symm.trans h.recursion.1

theorem Realizes.cut_U (h : Realizes G x) : cutU (whole G) = x.U :=
  (h.sum_subsets (fun g => mon (blocks g))).symm.trans h.recursion.2

/-- Every abstract rooted tree has a realization as a finite simple
tree. Its order and both polynomials agree with the graph definitions. -/
theorem cut_sum (x : RTree) :
    ∃ G, Realizes G x ∧ (whole G).IsTree ∧ Fintype.card G.V = x.order ∧
      cutP (whole G) G.root = x.P ∧ cutU (whole G) = x.U := by
  obtain ⟨G,h⟩ := exists_model x
  exact ⟨G,h,h.tree,h.sizes.1,h.cut_P,h.cut_U⟩

theorem cut_complete (G : SimpleGraph V) (r : V) :
    complete (Fintype.card V) (cutP G r) = cutU G := by
  rw [cutP,cutU,complete_sum]
  exact sum_congr rfl (fun _ _ => complete_mon _ _)

end StanleyM3.Cuts
