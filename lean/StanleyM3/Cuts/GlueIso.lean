module
public import StanleyM3.Cuts.SplitTree

@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

variable {G H : Model} {F : SimpleGraph V} {s : Set V} {u v : V}

theorem adj_index {x y : G.V} : (whole G).Adj x y ↔ ∃ e, edge G e = s(x,y) := by
  rw [← mem_edgeSet]
  constructor
  · intro he
    obtain ⟨i,hi⟩ := onto_edges G ⟨_,he⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  rintro ⟨e,he⟩
  rw [← he]
  exact (edgeIndex G e).property

theorem left_adj (x y : G.V) :
    (whole (graft G H)).Adj (left G H x) (left G H y) ↔ (whole G).Adj x y := by
  rw [adj_index,adj_index]
  constructor
  · rintro ⟨(_|e|e),he⟩ <;> simp [edge,graft,left] at he
    exact ⟨e,Sym2.eq_iff.mpr he⟩
  rintro ⟨e,he⟩
  exact ⟨some (.inl e),congrArg (Sym2.map (left G H)) he⟩

theorem right_adj (x y : H.V) :
    (whole (graft G H)).Adj (right G H x) (right G H y) ↔ (whole H).Adj x y := by
  rw [adj_index,adj_index]
  constructor
  · rintro ⟨(_|e|e),he⟩ <;> simp [edge,graft,right] at he
    exact ⟨e,Sym2.eq_iff.mpr he⟩
  rintro ⟨e,he⟩
  exact ⟨some (.inr e),congrArg (Sym2.map (right G H)) he⟩

theorem bridge_adj (x : G.V) (y : H.V) :
    (whole (graft G H)).Adj (left G H x) (right G H y) ↔ x = G.root ∧ y = H.root := by
  rw [adj_index]
  constructor
  · rintro ⟨(_|e|e),he⟩ <;> simp [edge,graft,right,left] at he
    exact ⟨he.1.symm,he.2.symm⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨none,rfl⟩

omit [Fintype V] in
theorem glue (a : whole G ≃g F.induce s) (b : whole H ≃g F.induce sᶜ)
    (ha : (a G.root).val = u) (hb : (b H.root).val = v)
    (hc : ∀ x ∈ s, ∀ y ∈ sᶜ, (F.Adj x y ↔ x = u ∧ y = v)) :
    ∃ e : whole (graft G H) ≃g F, e (graft G H).root = u := by
  let e : (graft G H).V ≃ V :=
    (Equiv.sumCongr a.toEquiv b.toEquiv).trans (Equiv.Set.sumCompl s)
  have el (x : G.V) : e (left G H x) = (a x).val := rfl
  have er (y : H.V) : e (right G H y) = (b y).val := rfl
  have cross (x : G.V) (y : H.V) :
      F.Adj (e (left G H x)) (e (right G H y)) ↔
        (whole (graft G H)).Adj (left G H x) (right G H y) := by
    rw [el,er,hc _ (a x).property _ (b y).property,bridge_adj,← ha,← hb,
      Subtype.val_inj,Subtype.val_inj,a.injective.eq_iff,b.injective.eq_iff]
  refine ⟨⟨e,?_⟩,ha⟩
  rintro (x|x) (y|y)
  · exact (a.map_adj_iff).trans (left_adj _ _).symm
  · exact cross x y
  · exact (F.adj_comm _ _).trans ((cross y x).trans ((whole _).adj_comm _ _))
  exact (b.map_adj_iff).trans (right_adj _ _).symm

end StanleyM3.Cuts
