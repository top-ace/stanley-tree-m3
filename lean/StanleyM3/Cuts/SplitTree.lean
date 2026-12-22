module
public import StanleyM3.Cuts.Relabelling

@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

variable {G : SimpleGraph V} {u v : V}
omit [Fintype V] in
theorem component_tree (h : G.IsAcyclic) {F : SimpleGraph V} (hf : F ≤ G)
    (s : Set V) (hs : ∀ w, w ∈ s ↔ F.Reachable u w) :
    (G.induce s).IsTree := by
  have he : s = (F.connectedComponentMk u).supp := by
    ext w
    rw [hs,ConnectedComponent.mem_supp_iff,eq_comm]
    exact ⟨ConnectedComponent.sound,ConnectedComponent.exact⟩
  rw [he]
  refine ⟨?_,h.induce _⟩
  apply (F.connectedComponentMk u).connected_toSimpleGraph.mono
  intro a b hab
  exact hf (show F.Adj a.val b.val from hab)

omit [Fintype V] in
theorem fork (h : G.Connected) (u v w : V) :
    (G.deleteEdges {s(u,v)}).Reachable u w ∨ (G.deleteEdges {s(u,v)}).Reachable v w := by
  have hh := h.preconnected u w
  rw [reachable_iff_reflTransGen] at hh
  induction hh with
  | refl => exact Or.inl .rfl
  | @tail a b _ he ih =>
    by_cases hd : s(a,b) = s(u,v)
    · rcases Sym2.eq_iff.mp hd with ⟨_,h⟩|⟨_,h⟩
      · exact .inr (by rw [h])
      exact .inl (by rw [h])
    have hr := (deleteEdges_adj.mpr ⟨he,show s(a,b) ∉ ({s(u,v)} : Set (Sym2 V)) from hd⟩).reachable
    exact ih.imp (fun h => h.trans hr) (fun h => h.trans hr)

omit [Fintype V] in
theorem split_tree (h : G.IsTree) (he : G.Adj u v) :
    ∃ s : Set V, u ∈ s ∧ v ∈ sᶜ ∧ (G.induce s).IsTree ∧ (G.induce sᶜ).IsTree ∧
      ∀ a ∈ s, ∀ b ∈ sᶜ, (G.Adj a b ↔ a = u ∧ b = v) := by
  let F := G.deleteEdges {s(u,v)}
  have hn : ¬ F.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h.isAcyclic he)
  let S := {a | F.Reachable u a}
  have hS : ∀ w, w ∈ Sᶜ ↔ F.Reachable v w := by
    intro w
    exact ⟨fun hh => (fork h.connected u v w).resolve_left hh,fun hh h' => hn (h'.trans hh.symm)⟩
  refine ⟨S,Reachable.rfl,hn,component_tree h.isAcyclic (deleteEdges_le {s(u,v)}) S
    (u := u) (fun _ => Iff.rfl),component_tree h.isAcyclic (deleteEdges_le _) _ hS,?_⟩
  intro a ha b hb
  constructor
  · intro had
    have eq : s(a,b) = s(u,v) := by
      by_contra hne
      have h' : F.Adj a b := deleteEdges_adj.mpr ⟨had,hne⟩
      exact hb ((show F.Reachable u a from ha).trans h'.reachable)
    exact (Sym2.eq_iff.mp eq).resolve_right (fun hh => hn (hh.1 ▸ (show F.Reachable u a from ha)))
  rintro ⟨rfl,rfl⟩
  exact he

omit [Fintype V] in
theorem neighbor_or_single (h : G.Connected) (u : V) :
    (∃ v, G.Adj u v) ∨ (∀ v, v = u) := by
  by_cases hs : ∃ v, G.Adj u v
  · exact Or.inl hs
  right
  intro v
  obtain ⟨w⟩ := h.preconnected u v
  cases w with
  | nil => rfl
  | cons h _ => exact (hs ⟨_,h⟩).elim

end StanleyM3.Cuts
