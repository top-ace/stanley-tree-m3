module
public import StanleyM3.Cuts.GlueIso

@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

/-- A rooted isomorphism, with no auxiliary labels on the abstract tree. -/
def Represents (F : SimpleGraph V) (u : V) (x : RTree) :=
  ∃ G, Realizes G x ∧ ∃ e : whole G ≃g F, e G.root = u

variable {F : SimpleGraph V} {u : V} {x : RTree}

omit [Fintype V] in
theorem isolated (h : ∀ v, v = u) : Represents F u (node 0) := by
  let f : leaf.V ≃ V := {
    toFun := fun _ => u
    invFun := fun _ => ()
    left_inv := fun x => by cases x; rfl
    right_inv := fun x => (h x).symm }
  refine ⟨leaf,.single,⟨f,?_⟩,rfl⟩
  rintro ⟨⟩ ⟨⟩
  exact iff_of_false (F.loopless.irrefl _) ((whole leaf).loopless.irrefl _)

theorem from_graph (F : SimpleGraph V) (u : V) (h : F.IsTree) :
    ∃ x, Represents F u x := by
  suffices ∀ n : ℕ, ∀ (W : Type) [Fintype W], Fintype.card W < n →
      ∀ (J : SimpleGraph W) (v : W), J.IsTree → ∃ x, Represents J v x by
    exact this _ V (Nat.lt_succ_self _) F u h
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro W inst hw J r ht
    rcases neighbor_or_single ht.connected r with ⟨v,hv⟩|hs
    · obtain ⟨s,hr,hv',hl,hr',hc⟩ := split_tree ht hv
      have h₁ : Fintype.card s < Fintype.card W :=
        Fintype.card_subtype_lt (p := fun x => x ∈ s) (x := v) hv'
      have h₂ : Fintype.card (sᶜ : Set W) < Fintype.card W :=
        Fintype.card_subtype_lt (p := fun x => x ∈ sᶜ) (x := r) (fun h => h hr)
      obtain ⟨x,G,hG,a,ha⟩ := ih s (by omega) (J.induce s) ⟨r,hr⟩ hl
      obtain ⟨y,H,hH,b,hb⟩ := ih (sᶜ : Set W) (by omega) (J.induce sᶜ) ⟨v,hv'⟩ hr'
      obtain ⟨e,he⟩ := glue a b (congrArg Subtype.val ha) (congrArg Subtype.val hb) hc
      have hg : Realizes G (node x.children) := by rwa [node_children]
      exact ⟨_,_,.attach hg hH,e,he⟩
    exact ⟨_,isolated hs⟩

theorem Represents.agrees (h : Represents F u x) :
    F.IsTree ∧ Fintype.card V = x.order ∧ cutP F u = x.P ∧ cutU F = x.U := by
  obtain ⟨G,hG,e,rfl⟩ := h
  refine ⟨?_,(Fintype.card_congr e.toEquiv).symm.trans hG.sizes.1,
    (iso_P e G.root).symm.trans hG.cut_P,(iso_U e G.root).symm.trans hG.cut_U⟩
  exact e.isTree_iff.mp hG.tree

/-- Converse to cut_sum, including uniqueness of the unordered tree. -/
theorem graph_cut_sum (F : SimpleGraph V) (u : V) (h : F.IsTree) :
    ∃! x : RTree, Represents F u x ∧ Fintype.card V = x.order ∧
      cutP F u = x.P ∧ cutU F = x.U := by
  obtain ⟨x,hx⟩ := from_graph F u h
  refine ⟨x,⟨hx,hx.agrees.2⟩,fun y hy => ?_⟩
  exact P_injective (hy.2.2.1.symm.trans hx.agrees.2.2.1)

end StanleyM3.Cuts
