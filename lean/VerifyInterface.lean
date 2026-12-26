module
public import StanleyM3.Main
public import Mathlib.Combinatorics.SimpleGraph.Star

/-! Independent statement checks. The input predicates below use only
Mathlib. In particular the comparison of the two graphs is a comparison
of cardinalities of sets of functions into the positive integers. -/
@[expose] public section
noncomputable section
namespace StanleyM3.InterfaceCheck
open SimpleGraph Finset
open scoped Classical
set_option autoImplicit false
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

def side (G : SimpleGraph V) (u v : V) :=
  (univ.filter fun z => (G.deleteEdges {s(u,v)}).Reachable v z).card

def splitSize (G : SimpleGraph V) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => min (side G u v) (side G v u),fun _ _ => min_comm ..⟩

abbrev Colorings (G : SimpleGraph V) (d : ℕ+ →₀ ℕ) :=
  {f : V → ℕ+ // (∀ v w,G.Adj v w → f v ≠ f w) ∧
      (∑ v,Finsupp.single (f v) (1:ℕ)) = d}

def asColoring (G : SimpleGraph V) (d : ℕ+ →₀ ℕ) : Colorings G d ≃ NW.Fiber G d where
  toFun f := ⟨Coloring.mk f.1 (fun {v w} => f.2.1 v w),f.2.2⟩
  invFun c := ⟨c.1,fun _ _ h => c.1.valid h,c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_colorings (G : SimpleGraph V) (d : ℕ+ →₀ ℕ) : Finite (Colorings G d) := by
  let _ := NW.finite_fiber G d
  exact Finite.of_equiv _ (asColoring G d).symm

theorem from_counts (hg : G.IsTree) (hh : H.IsTree)
    (hm : 3 ≤ (G.edgeFinset.filter fun e => ∀ f∈G.edgeFinset,splitSize G f ≤ splitSize G e).card)
    (hc : ∀ d : ℕ+ →₀ ℕ,Nat.card (Colorings G d) = Nat.card (Colorings H d)) :
    Nonempty (G ≃g H) := by
  apply reconstruct_of_three_maximizers hg hh hm
  ext d
  rw [NW.ordinaryX_coeff,NW.ordinaryX_coeff,← Nat.card_congr (asColoring G d),
    ← Nat.card_congr (asColoring H d),hc]


theorem star_side {r v : V} (hv : v≠r) : side (starGraph r) r v=1 := by
  have he : ((starGraph r).deleteEdges {s(r,v)}).neighborSet v=∅ := by
    ext x
    simp only [mem_neighborSet,deleteEdges_adj,starGraph_adj,Set.mem_singleton_iff,
      Set.notMem_empty,iff_false]
    rintro ⟨⟨_,h⟩,h'⟩
    rw [h.resolve_left hv] at h'
    exact h' Sym2.eq_swap
  have hs : (univ.filter fun z => ((starGraph r).deleteEdges {s(r,v)}).Reachable v z)={v} := by
    ext z
    rw [mem_filter,mem_singleton]
    refine ⟨fun h => by_contra fun hn => not_reachable_of_neighborSet_right_eq_empty hn he h.2.symm,
      fun h => ⟨mem_univ _,by rw [h]⟩⟩
  rw [side,hs,card_singleton]

theorem star_edge (r : V) {e : Sym2 V} (he : e ∈ (starGraph r).edgeSet) :
    splitSize (starGraph r) e=1 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hne,hx|hy⟩ := starGraph_adj.mp ((starGraph r).mem_edgeSet.mp he)
    · subst x
      change min (side (starGraph r) r y) (side (starGraph r) y r)=1
      rw [star_side hne.symm]
      exact min_eq_left (Centroid.branch_pos ..)
    subst y
    change min (side (starGraph r) x r) (side (starGraph r) r x)=1
    rw [star_side hne]
    exact min_eq_right (Centroid.branch_pos ..)

theorem every_edge (h : G.IsTree) (hs : ∀ e∈G.edgeSet,splitSize G e = 1) :
    Centroid.m G=Fintype.card V-1 := by
  rw [← card_maximizingEdges,maximizingEdges,filter_true_of_mem]
  · have := h.card_edgeFinset
    omega
  intro e he f hf
  exact (hs f (mem_edgeFinset.mp hf)).le.trans (hs e (mem_edgeFinset.mp he)).ge

theorem star_m (r : V) : Centroid.m (starGraph r)=Fintype.card V-1 :=
  every_edge (isTree_starGraph r) fun _ h => star_edge r h


/-- Covers the edgeless case, a bisection, two equal maxima, and
the smallest tree to which the headline theorem applies. -/
theorem threshold :
    Centroid.m (starGraph (0 : Fin 1))=0 ∧
    Centroid.m (starGraph (0 : Fin 2))=1 ∧
    Centroid.m (starGraph (0 : Fin 3))=2 ∧
    Centroid.m (starGraph (0 : Fin 4))=3 := by
  simp only [star_m,Fintype.card_fin]
  decide

theorem star_test (hh : H.IsTree)
    (hc : ∀ d : ℕ+ →₀ ℕ,Nat.card (Colorings (starGraph (0 : Fin 4)) d) =
      Nat.card (Colorings H d)) : Nonempty (starGraph (0 : Fin 4) ≃g H) := by
  apply main_theorem (isTree_starGraph _) hh threshold.2.2.2.ge
  ext d
  rw [NW.ordinaryX_coeff,NW.ordinaryX_coeff,← Nat.card_congr (asColoring _ d),
    ← Nat.card_congr (asColoring H d),hc]

/- The next statement works in unrelated universes. Vertex counts, edge
witnesses and the conclusion can all be expressed with Mathlib alone. -/
universe u v
variable {A : Type u} {B : Type v} {S : SimpleGraph A} {T : SimpleGraph B}

abbrev Classes (S : SimpleGraph A) (d : ℕ+ →₀ ℕ) :=
  {f : A → ℕ+ // (∀ a b, S.Adj a b → f a ≠ f b) ∧
     ∀ c, Nat.card {a // f a = c} = d c}

def classesIso (e : S ≃g T) (d : ℕ+ →₀ ℕ) : Classes S d ≃ Classes T d := by
  refine Equiv.subtypeEquiv (e.toEquiv.arrowCongr (Equiv.refl _)) ?_
  intro f
  change _ ↔ (∀ a b, T.Adj a b → f (e.symm a) ≠ f (e.symm b)) ∧
    ∀ c, Nat.card {a // f (e.symm a) = c} = d c
  refine and_congr ⟨fun h a b hab => h _ _ (e.symm.map_adj_iff.mpr hab), ?_⟩ ?_
  · intro h a b hab
    simpa only [e.symm_apply_apply] using h (e a) (e b) (e.map_adj_iff.mpr hab)
  apply forall_congr'
  intro c
  have eq : Nat.card {a // f (e.symm a) = c} = Nat.card {a // f a = c} :=
    Nat.card_congr (Equiv.subtypeEquiv e.symm.toEquiv (fun _ => Iff.rfl))
  rw [eq]

theorem color_count (f : V → ℕ+) (c : ℕ+) :
    (∑ a, Finsupp.single (f a) (1 : ℕ)) c = Nat.card {a // f a = c} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, sum_boole, Nat.cast_id]

def toCounts (G : SimpleGraph V) (d : ℕ+ →₀ ℕ) : Colorings G d ≃ Classes G d := by
  refine Equiv.subtypeEquivRight fun f => and_congr_right fun _ => ?_
  simp only [Finsupp.ext_iff, color_count]

theorem classes_finite [Finite A] (S : SimpleGraph A) (d : ℕ+ →₀ ℕ) :
    Finite (Classes S d) := by
  let e := Iso.map (Finite.equivFin A) S
  let _ := finite_colorings (S.map (Finite.equivFin A)) d
  exact Finite.of_equiv _ ((toCounts _ d).trans (classesIso e d).symm)

abbrev smaller (S : SimpleGraph A) (a b : A) :=
  min (Nat.card {z // (S.deleteEdges {s(a,b)}).Reachable a z})
      (Nat.card {z // (S.deleteEdges {s(a,b)}).Reachable b z})

def deletedIso (e : S ≃g T) (a b : A) :
    S.deleteEdges {s(a,b)} ≃g T.deleteEdges {s(e a,e b)} where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    change (T.deleteEdges _).Adj (e x) (e y) ↔ _
    rw [deleteEdges_adj, deleteEdges_adj, e.map_adj_iff, Set.mem_singleton_iff,
      Set.mem_singleton_iff]
    exact and_congr Iff.rfl (not_congr ((Sym2.map.injective e.injective).eq_iff
      (a := s(x,y)) (b := s(a,b))))

theorem reachable_card (e : S ≃g T) (a : A) :
    Nat.card {z // S.Reachable a z} = Nat.card {z // T.Reachable (e a) z} :=
  Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (fun _ => (Iso.reachable_iff (φ := e)).symm))

theorem smaller_iso (e : S ≃g T) (a b : A) :
    smaller S a b = smaller T (e a) (e b) :=
  congrArg₂ min (reachable_card (deletedIso e a b) a) (reachable_card (deletedIso e a b) b)

theorem smaller_split (G : SimpleGraph V) (a b : V) : smaller G a b = splitSize G s(a,b) := by
  change _ = min (side G a b) (side G b a)
  unfold smaller side
  rw [min_comm, Sym2.eq_swap (a := b) (b := a)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]

abbrev ThreeEdges (S : SimpleGraph A) :=
  ∃ a b : Fin 3 → A, Function.Injective (fun i => s(a i,b i)) ∧
    (∀ i, S.Adj (a i) (b i)) ∧
    ∀ i x y, S.Adj x y → smaller S x y ≤ smaller S (a i) (b i)

theorem edges_iso (e : S ≃g T) (h : ThreeEdges S) : ThreeEdges T := by
  obtain ⟨a,b,hi,he,hm⟩ := h
  refine ⟨fun i => e (a i),fun i => e (b i),(Sym2.map.injective e.injective).comp hi,
    fun i => e.map_adj_iff.mpr (he i),?_⟩
  intro i x y
  obtain ⟨r,rfl⟩ := e.surjective x
  obtain ⟨s,rfl⟩ := e.surjective y
  rw [← smaller_iso, ← smaller_iso, e.map_adj_iff]
  exact hm i r s

theorem edges_card (h : ThreeEdges G) :
    3 ≤ (G.edgeFinset.filter fun e => ∀ f ∈ G.edgeFinset,splitSize G f ≤ splitSize G e).card := by
  obtain ⟨a,b,hi,he,hm⟩ := h
  rw [← Fintype.card_fin 3, ← card_univ]
  refine card_le_card_of_injOn (fun i : Fin 3 => s(a i,b i)) ?_ hi.injOn
  intro i _
  refine mem_filter.mpr ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr (he i)),?_⟩
  intro f hf
  induction f using Sym2.inductionOn with
  | _ x y =>
    rw [← smaller_split, ← smaller_split]
    exact hm i x y (G.mem_edgeSet.mp (mem_edgeFinset.mp hf))

theorem threeEdges_iff (G : SimpleGraph V) : ThreeEdges G ↔ 3 ≤ Centroid.m G := by
  rw [← card_maximizingEdges]
  refine ⟨fun h => edges_card h,fun hm => ?_⟩
  rw [← Fintype.card_fin 3, ← Fintype.card_coe] at hm
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hm
  have hu : ∀ i, ∃ x y, s(x,y) = (f i).val :=
    fun i => (Sym2.exists (f := fun e => e = (f i).val)).mp ⟨_, rfl⟩
  choose a b hab using hu
  have hf (i : Fin 3) : s(a i,b i) ∈ maximizingEdges G := (hab i).symm ▸ (f i).property
  refine ⟨a,b,fun i j hij => f.injective (Subtype.ext ?_),?_,?_⟩
  · exact (hab i).symm.trans (hij.trans (hab j))
  · exact fun i => G.mem_edgeSet.mp (mem_edgeFinset.mp (mem_filter.mp (hf i)).1)
  intro i x y hxy
  rw [smaller_split, smaller_split]
  exact (mem_filter.mp (hf i)).2 s(x,y) (mem_edgeFinset.mpr (G.mem_edgeSet.mpr hxy))

theorem classes_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    (∀ d, Nat.card (Classes G d) = Nat.card (Classes H d)) ↔ NW.ordinaryX G = NW.ordinaryX H := by
  rw [MvPowerSeries.ext_iff]
  apply forall_congr'
  intro d
  rw [NW.ordinaryX_coeff,NW.ordinaryX_coeff,← Nat.card_congr (asColoring G d),
    ← Nat.card_congr (asColoring H d),Nat.card_congr (toCounts G d),Nat.card_congr (toCounts H d)]
  exact Nat.cast_inj.symm

/-- A statement with only Mathlib symbols in its type. The three witnesses
are distinct as unordered edges. The counts prescribe the size of every
colour class. Neither an enumeration nor a bound on the number of colours
is required. -/
theorem among_finite_trees [Finite A] [Finite B] (hS : S.IsTree) (hT : T.IsTree)
    (hm : ∃ a b : Fin 3 → A, Function.Injective (fun i => s(a i,b i)) ∧
       (∀ i, S.Adj (a i) (b i)) ∧ ∀ i x y, S.Adj x y →
       min (Nat.card {z // (S.deleteEdges {s(x,y)}).Reachable x z})
           (Nat.card {z // (S.deleteEdges {s(x,y)}).Reachable y z}) ≤
       min (Nat.card {z // (S.deleteEdges {s(a i,b i)}).Reachable (a i) z})
           (Nat.card {z // (S.deleteEdges {s(a i,b i)}).Reachable (b i) z}))
    (he : ∀ d : ℕ+ →₀ ℕ,
       Nat.card {f : A → ℕ+ // (∀ a b, S.Adj a b → f a ≠ f b) ∧
          ∀ c, Nat.card {a // f a = c} = d c} =
       Nat.card {f : B → ℕ+ // (∀ a b, T.Adj a b → f a ≠ f b) ∧
          ∀ c, Nat.card {a // f a = c} = d c}) :
    Nonempty (S ≃g T) := by
  let e := Iso.map (Finite.equivFin A) S
  let e' := Iso.map (Finite.equivFin B) T
  have ha := e.isTree_iff.mp hS
  have hb := e'.isTree_iff.mp hT
  have hc := edges_card (edges_iso e hm)
  suffices p : Nonempty (S.map (Finite.equivFin A) ≃g T.map (Finite.equivFin B)) by
    obtain ⟨f⟩ := p
    exact ⟨(e.trans f).trans e'.symm⟩
  apply from_counts ha hb hc
  intro d
  rw [Nat.card_congr (toCounts _ d), Nat.card_congr (toCounts _ d),
    ← Nat.card_congr (classesIso e d), ← Nat.card_congr (classesIso e' d)]
  exact he d

end StanleyM3.InterfaceCheck

#print axioms StanleyM3.InterfaceCheck.side
#print axioms StanleyM3.InterfaceCheck.splitSize
#print axioms StanleyM3.InterfaceCheck.Colorings
#print axioms StanleyM3.InterfaceCheck.asColoring
#print axioms StanleyM3.InterfaceCheck.finite_colorings
#print axioms StanleyM3.InterfaceCheck.from_counts
#print axioms StanleyM3.InterfaceCheck.star_side
#print axioms StanleyM3.InterfaceCheck.star_edge
#print axioms StanleyM3.InterfaceCheck.every_edge
#print axioms StanleyM3.InterfaceCheck.star_m
#print axioms StanleyM3.InterfaceCheck.threshold
#print axioms StanleyM3.InterfaceCheck.star_test
#print axioms StanleyM3.InterfaceCheck.Classes
#print axioms StanleyM3.InterfaceCheck.classesIso
#print axioms StanleyM3.InterfaceCheck.color_count
#print axioms StanleyM3.InterfaceCheck.toCounts
#print axioms StanleyM3.InterfaceCheck.classes_finite
#print axioms StanleyM3.InterfaceCheck.smaller
#print axioms StanleyM3.InterfaceCheck.deletedIso
#print axioms StanleyM3.InterfaceCheck.reachable_card
#print axioms StanleyM3.InterfaceCheck.smaller_iso
#print axioms StanleyM3.InterfaceCheck.smaller_split
#print axioms StanleyM3.InterfaceCheck.ThreeEdges
#print axioms StanleyM3.InterfaceCheck.edges_iso
#print axioms StanleyM3.InterfaceCheck.edges_card
#print axioms StanleyM3.InterfaceCheck.threeEdges_iff
#print axioms StanleyM3.InterfaceCheck.classes_iff
#print axioms StanleyM3.InterfaceCheck.among_finite_trees
