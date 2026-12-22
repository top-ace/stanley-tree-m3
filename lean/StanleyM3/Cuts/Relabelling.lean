module
public import StanleyM3.CutSum

@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

def moveBlock (e : G ≃g H) : Finset V ↪ Finset W :=
  ⟨Finset.map e.toEquiv.toEmbedding,map_injective _⟩

theorem iso_block (e : G ≃g H) (x : V) : moveBlock e (block G x) = block H (e x) := by
  ext y
  obtain ⟨z,rfl⟩ := e.surjective y
  change e.toEquiv.toEmbedding z ∈ (block G x).map e.toEquiv.toEmbedding ↔ _
  rw [Finset.mem_map',mem_block,mem_block]
  exact Iso.reachable_iff.symm

theorem iso_other (e : G ≃g H) (x : V) :
    (others G x).map (moveBlock e) = others H (e x) := by
  ext c
  rw [mem_map,mem_others]
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨u,h,rfl⟩ := mem_others.mp hd
    exact ⟨e u,mt Iso.reachable_iff.mp h,(iso_block e u).symm⟩
  rintro ⟨v,h,rfl⟩
  obtain ⟨u,rfl⟩ := e.surjective v
  exact ⟨_,mem_others.mpr ⟨u,mt Iso.reachable_iff.mpr h,rfl⟩,iso_block e u⟩

theorem iso_mon (e : G ≃g H) (x : V) :
    mon (others G x) = mon (others H (e x)) := by
  rw [← iso_other,mon,mon,prod_map]
  simp [moveBlock]

omit [Fintype V] [Fintype W] in
theorem edge_back (e : G ≃g H) (s : Sym2 V) : Sym2.map e.symm (Sym2.map e s) = s := by
  induction s using Sym2.inductionOn with
  | _ x y => rw [Sym2.map_mk,Sym2.map_mk,e.symm_apply_apply,e.symm_apply_apply]

def edgeMove (e : G ≃g H) : Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map e,Function.LeftInverse.injective (g := Sym2.map e.symm) (edge_back e)⟩

omit [Fintype V] [Fintype W] in
theorem edge_inverse (e : G ≃g H) (S : Finset (Sym2 W)) :
    (S.map (edgeMove e.symm)).map (edgeMove e) = S := by
  rw [Finset.map_map]
  have he : (edgeMove e.symm).trans (edgeMove e) = Function.Embedding.refl _ :=
    Function.Embedding.ext (edge_back e.symm)
  rw [he,map_refl]

theorem moves_subset (e : G ≃g H) {S : Finset (Sym2 V)} (h : S ∈ G.edgeFinset.powerset) :
    S.map (edgeMove e) ∈ H.edgeFinset.powerset := by
  apply mem_powerset.mpr
  intro a ha
  obtain ⟨s,hs,rfl⟩ := mem_map.mp ha
  exact mem_edgeFinset.mpr (e.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp (mem_powerset.mp h hs)))

def cutIso (e : G ≃g H) (S : Finset (Sym2 V)) :
    G.deleteEdges ↑S ≃g H.deleteEdges ↑(S.map (edgeMove e)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    change (H.deleteEdges _).Adj (e a) (e b) ↔ _
    rw [deleteEdges_adj,deleteEdges_adj,e.map_adj_iff,Finset.mem_coe,Finset.mem_coe]
    change _ ∧ (edgeMove e) s(a,b) ∉ S.map (edgeMove e) ↔ _
    rw [Finset.mem_map']

theorem iso_P (e : G ≃g H) (x : V) : cutP G x = cutP H (e x) := by
  refine sum_bij (fun S _ => S.map (edgeMove e)) (fun _ h => moves_subset e h)
    (fun _ _ _ _ h => map_injective _ h) ?_ (fun S _ => iso_mon (cutIso e S) x)
  exact fun S h => ⟨_,moves_subset e.symm h,edge_inverse e S⟩

theorem iso_U (e : G ≃g H) (x : V) : cutU G = cutU H := by
  rw [← cut_complete G x,← cut_complete H (e x),iso_P e,Fintype.card_congr e.toEquiv]

end StanleyM3.Cuts
