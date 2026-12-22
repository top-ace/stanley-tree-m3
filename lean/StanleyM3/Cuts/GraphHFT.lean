module
public import StanleyM3.Cuts.RootIso
public import StanleyM3.HFT.ProfileField

@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree HFT HFT.IntegralTree HFT.Profiles
open scoped Classical
variable {V W Z' : Type} [Fintype V] [Fintype W] [Fintype Z']
variable {F : SimpleGraph V} {G : SimpleGraph W} {J : SimpleGraph Z'}
variable {v : V} {u : W} {z : Z'} {b : ℕ}

/-- The Homogeneous Factor Theorem stated entirely with ordinary finite
simple graphs, root-preserving isomorphisms and sums over deleted edges. -/
theorem graph_HFT {f : R} (hF : F.IsTree) (hG : G.IsTree)
    (hne : ¬∃ e : F ≃g G, e v = u) (he : Fintype.card V = Fintype.card W)
    (hi : Irreducible f) (hh : ∃ d, 0 < d ∧ Pure d f) (hd : f ∣ cutP F v-cutP G u) :
    ∃ r : ℕ, ∃ T : SimpleGraph (Fin r), T.IsTree ∧ Factor f r ∧
      (∃ c : ℚ, c ≠ 0 ∧ f = MvPolynomial.C c * cutU T) ∧
      (∃ A : Z, PrimitiveRep f A ∧ embed A = cutU T) ∧
      ∀ A : Z, PrimitiveRep f A →
        (A.coeff (Finsupp.single 1 r) = 1 ∨ A.coeff (Finsupp.single 1 r) = -1) := by
  obtain ⟨x,hx⟩ := from_graph F v hF
  obtain ⟨y,hy⟩ := from_graph G u hG
  have hn : x ≠ y := by rintro rfl; exact hne (hx.iso hy)
  rw [hx.agrees.2.2.1,hy.agrees.2.2.1] at hd
  rw [hx.agrees.2.1,hy.agrees.2.1] at he
  obtain ⟨t,ht,_,hc,ha,hs⟩ := theorem_HFT hn he hi hh hd
  obtain ⟨M,_,hm,hsize,_,hu⟩ := cut_sum t
  let e := Fintype.equivFinOfCardEq hsize
  let T := (whole M).map e
  have d : whole M ≃g T := Iso.map e _
  have hv : cutU T = t.U := (iso_U d M.root).symm.trans hu
  refine ⟨_,T,d.isTree_iff.mp hm,ht,by rwa [hv],⟨Uz t,ha,?_⟩,fun A h => (hs A h).2⟩
  rw [hv,embed_U]

end StanleyM3.Cuts
