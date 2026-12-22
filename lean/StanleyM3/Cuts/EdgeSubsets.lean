module
public import StanleyM3.Cuts.Realization

@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G H : Model} {A : Mask G} {B : Mask H} {b : Bool}

variable {x : RTree}

def removed (G : Model) (A : Mask G) : Finset (Sym2 G.V) :=
  (whole G).edgeFinset.filter (fun e => e ∉ edge G '' {i | A i = true})

theorem Realizes.edge_injective (h : Realizes G x) : Function.Injective (edge G) :=
  fun _ _ he => h.bijective.injective (Subtype.ext he)

theorem removed_subset (G : Model) (A : Mask G) : removed G A ⊆ (whole G).edgeFinset :=
  filter_subset _ _

theorem delete_eq (G : Model) (A : Mask G) :
    (whole G).deleteEdges ↑(removed G A) = kept G A := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  rw [deleteEdges_adj,Finset.mem_coe,removed,mem_filter,mem_edgeFinset,mem_edgeSet,
    kept,fromEdgeSet_adj]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨by_contra fun h' => hn ⟨h,h'⟩,h.ne⟩
  rintro ⟨⟨e,ha,he⟩,hn⟩
  exact ⟨(fromEdgeSet_adj _).mpr ⟨⟨e,rfl,he⟩,hn⟩,fun h => h.2 ⟨e,ha,he⟩⟩

theorem Realizes.index_removed (h : Realizes G x) (A : Mask G) (i : G.E) :
    edge G i ∈ removed G A ↔ A i = false := by
  rw [removed,mem_filter,mem_edgeFinset]
  have hm : edge G i ∈ (whole G).edgeSet := (edgeIndex G i).property
  constructor
  · intro he
    exact Bool.eq_false_iff.mpr (fun hh => he.2 ⟨i,hh,rfl⟩)
  intro hh
  refine ⟨hm,?_⟩
  rintro ⟨j,hj,he⟩
  have := h.edge_injective he
  subst j
  exact Bool.false_ne_true (hh.symm.trans hj)

theorem Realizes.removed_injective (h : Realizes G x) : Function.Injective (removed G) := by
  intro A B he
  funext i
  have hh := h.index_removed A i
  rw [he,h.index_removed] at hh
  cases e : A i <;> cases e' : B i <;> simp_all

theorem Realizes.removed_onto (h : Realizes G x) {s : Finset (Sym2 G.V)}
    (hs : s ⊆ (whole G).edgeFinset) : ∃ A, removed G A = s := by
  let A := fun i => if edge G i ∈ s then false else true
  refine ⟨A,?_⟩
  ext e
  by_cases he : e ∈ (whole G).edgeFinset
  · obtain ⟨i,hi⟩ := onto_edges G ⟨e,mem_edgeFinset.mp he⟩
    have hi' : edge G i = e := congrArg Subtype.val hi
    rw [← hi',h.index_removed]
    simp [A]
  exact iff_of_false (mt (fun he => removed_subset _ _ he) he) (mt (fun h => hs h) he)

theorem Realizes.sum_subsets (h : Realizes G x) (f : SimpleGraph G.V → R) :
    ∑ A : Mask G, f (kept G A) =
      ∑ s ∈ (whole G).edgeFinset.powerset, f ((whole G).deleteEdges ↑s) := by
  refine sum_bij (fun A _ => removed G A) (fun A _ => mem_powerset.mpr (removed_subset G A))
    (fun _ _ _ _ he => h.removed_injective he) ?_ (fun A _ => by rw [delete_eq])
  intro s hs
  obtain ⟨A,he⟩ := h.removed_onto (mem_powerset.mp hs)
  exact ⟨A,mem_univ A,he⟩

end StanleyM3.Cuts
