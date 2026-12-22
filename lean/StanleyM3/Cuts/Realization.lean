module
public import StanleyM3.Cuts.Graft

@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G H : Model} {A : Mask G} {B : Mask H} {b : Bool}

/-- A structural realization. Grafting attaches one new child to the
old root by exactly one edge. Any enumeration of a child multiset works. -/
inductive Realizes : Model → RTree → Prop
  | single : Realizes leaf (node 0)
  | attach {G H : Model} {s : Multiset RTree} {x : RTree} :
      Realizes G (node s) → Realizes H x → Realizes (graft G H) (node (x ::ₘ s))

variable {x : RTree}

theorem exists_model (x : RTree) : ∃ G, Realizes G x := by
  induction x using RTree.induction with
  | h s ih =>
    induction s using Multiset.induction_on with
    | empty => exact ⟨_,.single⟩
    | cons x s h =>
      obtain ⟨G,hG⟩ := h (fun y hy => ih _ (Multiset.mem_cons_of_mem hy))
      obtain ⟨H,hH⟩ := ih x (Multiset.mem_cons_self ..)
      exact ⟨_,.attach hG hH⟩

theorem Realizes.sizes (h : Realizes G x) :
    Fintype.card G.V = x.order ∧ Fintype.card G.E + 1 = x.order := by
  induction h with
  | single => simp [leaf]
  | @attach G H s y _ _ hg hh =>
    change Fintype.card (G.V ⊕ H.V) = _ ∧ Fintype.card (Option (G.E ⊕ H.E)) + 1 = _
    rw [Fintype.card_sum,Fintype.card_option,Fintype.card_sum,order_node,total_cons]
    rw [order_node] at hg
    omega

theorem Realizes.all_reach (h : Realizes G x) :
    ∀ v, (whole G).Reachable G.root v := by
  induction h with
  | single => intro v; cases v; exact .rfl
  | @attach G H s y _ _ hg hh =>
    have e : whole (graft G H) = joined true (G := G) (H := H) (fun _ => true) (fun _ => true) := by
      unfold whole joined
      congr 1
      funext i
      rcases i with _|e|e <;> rfl
    rw [e]
    rintro (v|v)
    · exact insideL.mpr (hg v)
    exact across.mpr ⟨rfl,.rfl,hh v⟩

def edgeIndex (G : Model) (e : G.E) : (whole G).edgeSet :=
  ⟨edge G e,(whole G).mem_edgeSet.mpr (active (G := G) (A := fun _ => true) (e := e) rfl)⟩

theorem onto_edges (G : Model) : Function.Surjective (edgeIndex G) := by
  rintro ⟨e,he⟩
  rw [whole,kept,edgeSet_fromEdgeSet] at he
  obtain ⟨i,_,hi⟩ := he.1
  exact ⟨i,Subtype.ext hi⟩

theorem Realizes.connected (h : Realizes G x) : (whole G).Connected :=
  (connected_iff _).mpr ⟨fun u v => (h.all_reach u).symm.trans (h.all_reach v),⟨G.root⟩⟩

theorem Realizes.edge_card (h : Realizes G x) : Nat.card (whole G).edgeSet = Nat.card G.E := by
  have hn := h.connected.card_vert_le_card_edgeSet_add_one
  have he := Nat.card_le_card_of_surjective _ (onto_edges G)
  rw [Nat.card_eq_fintype_card,h.sizes.1] at hn
  rw [Nat.card_eq_fintype_card (α := G.E)] at he ⊢
  have := h.sizes.2
  omega

theorem Realizes.tree (h : Realizes G x) : (whole G).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  exact ⟨h.connected,by rw [h.edge_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    h.sizes.1,h.sizes.2]⟩

theorem Realizes.bijective (h : Realizes G x) : Function.Bijective (edgeIndex G) :=
  (Nat.bijective_iff_surjective_and_card _).mpr ⟨onto_edges G,h.edge_card.symm⟩

theorem Realizes.recursion (h : Realizes G x) :
    partialSum G = x.P ∧ fullSum G = x.U := by
  induction h with
  | single =>
    constructor
    · simp [leaf_sum]
    rw [← restore,leaf_sum,U]
    simp [leaf]
  | @attach G H s y hG hH hg hh =>
    have he : partialSum (graft G H) = (node (y ::ₘ s)).P := by
      rw [graft_sum,hg.1,hh.1,hh.2,← Q_eq,P_node,P_node,forest_cons,mul_comm]
    exact ⟨he,by rw [← restore,he,(Realizes.attach hG hH).sizes.1]; rfl⟩

end StanleyM3.Cuts
