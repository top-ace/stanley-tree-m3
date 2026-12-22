module
public import StanleyM3.Cuts.GraphHFT

@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree HFT HFT.IntegralTree HFT.Profiles
open scoped Classical
variable {V W Z' : Type} [Fintype V] [Fintype W] [Fintype Z']
variable {F : SimpleGraph V} {G : SimpleGraph W} {J : SimpleGraph Z'}
variable {v : V} {u : W} {z : Z'} {b : ℕ}

open PowerSeries

/-- Coordinates obtained directly from the cut sum. -/
def cutVector (inv : Bool) (v : V) (h : F.IsTree) (hb : Fintype.card V = b) :
    Set.Ico 1 b → K b := fun i =>
  ⟨incl (if inv then coeff i ((wt (cutP F v) : R⟦X⟧).invOfUnit 1) else layer (cutP F v) i),by
    obtain ⟨x,hx⟩ := from_graph F v h
    have he := hx.agrees.2.1.symm.trans hb
    rw [hx.agrees.2.2.1,← component inv he i]
    exact (vector inv b x he i).property⟩

theorem cutVector_eq (inv : Bool) {x : RTree} (h : F.IsTree) (hb : Fintype.card V = b)
    (hx : Represents F v x) :
    cutVector inv v h hb = vector inv b x (hx.agrees.2.1.symm.trans hb) := by
  funext i
  apply Subtype.ext
  rw [component]
  simp only [cutVector,hx.agrees.2.2.1]

/-- Corollary 3.17 directly for three pairwise nonisomorphic rooted graphs,
with either the ordinary or the inverse weight profile. -/
theorem graph_noncol (inv : Bool) (hF : F.IsTree) (hG : G.IsTree) (hJ : J.IsTree)
    (hf : Fintype.card V = b) (hg : Fintype.card W = b) (hj : Fintype.card Z' = b)
    (hxy : ¬∃ e : F ≃g G, e v = u) (hxz : ¬∃ e : F ≃g J, e v = z)
    (hyz : ¬∃ e : G ≃g J, e u = z) :
    ¬Collinear (K b) ({cutVector inv v hF hf,cutVector inv u hG hg,cutVector inv z hJ hj} :
      Set (Set.Ico 1 b → K b)) := by
  obtain ⟨x,hx⟩ := from_graph F v hF
  obtain ⟨y,hy⟩ := from_graph G u hG
  obtain ⟨t,ht⟩ := from_graph J z hJ
  have e : x ≠ y := by rintro rfl; exact hxy (hx.iso hy)
  have e' : x ≠ t := by rintro rfl; exact hxz (hx.iso ht)
  have e'' : y ≠ t := by rintro rfl; exact hyz (hy.iso ht)
  rw [cutVector_eq inv hF hf hx,cutVector_eq inv hG hg hy,cutVector_eq inv hJ hj ht]
  exact Profiles.not_collinear inv e e' e'' _ _ _

end StanleyM3.Cuts
