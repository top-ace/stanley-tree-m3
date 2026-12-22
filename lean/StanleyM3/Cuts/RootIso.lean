module
public import StanleyM3.Cuts.FromGraph

@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {G H J L : Model} {x : RTree}

def Same (G H : Model) : Prop := ∃ e : whole G ≃g whole H, e G.root = H.root

theorem Same.refl (G : Model) : Same G G := ⟨Iso.refl,rfl⟩

theorem Same.trans (h : Same G H) (h' : Same H J) : Same G J := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact ⟨RelIso.trans a b,(congrArg b ha).trans hb⟩

theorem Same.symm (h : Same G H) : Same H G := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a.symm,by rw [← ha]; exact a.toEquiv.symm_apply_apply _⟩

theorem Same.attach (h : Same G J) (h' : Same H L) : Same (graft G H) (graft J L) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  let e := Equiv.sumCongr a.toEquiv b.toEquiv
  have cross (x : G.V) (y : H.V) :
      (whole (graft J L)).Adj (left J L (a x)) (right J L (b y)) ↔
        (whole (graft G H)).Adj (left G H x) (right G H y) := by
    rw [bridge_adj,bridge_adj,← ha,← hb,a.injective.eq_iff,b.injective.eq_iff]
  refine ⟨⟨e,?_⟩,congrArg (left J L) ha⟩
  rintro (x|x) (y|y)
  · exact (left_adj (G:=J) (H:=L) (a x) (a y)).trans (a.map_adj_iff.trans (left_adj _ _).symm)
  · exact cross x y
  · exact (adj_comm _ _ _).trans ((cross y x).trans (adj_comm _ _ _))
  exact (right_adj (G:=J) (H:=L) (b x) (b y)).trans (b.map_adj_iff.trans (right_adj _ _).symm)

def switch (G H J : Model) : (graft (graft G H) J).V ≃ (graft (graft G J) H).V where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr x
    | .inr x => .inl (.inr x)
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr x
    | .inr x => .inl (.inr x)
  left_inv := by rintro ((x|x)|x) <;> rfl
  right_inv := by rintro ((x|x)|x) <;> rfl

theorem switch_adj {a b : (graft (graft G H) J).V}
    (h : (whole (graft (graft G H) J)).Adj a b) :
    (whole (graft (graft G J) H)).Adj (switch G H J a) (switch G H J b) := by
  obtain ⟨i,hi⟩ := adj_index.mp h
  rw [adj_index]
  change ∃ e, edge _ e = Sym2.map (switch G H J) s(a,b)
  rw [← hi]
  rcases i with _|(_|e|e)|e
  · exact ⟨some (.inl none),rfl⟩
  · exact ⟨none,rfl⟩
  · exact ⟨some (.inl (some (.inl e))),rfl⟩
  · exact ⟨some (.inr e),rfl⟩
  exact ⟨some (.inl (some (.inr e))),rfl⟩

theorem Same.swap (G H J : Model) :
    Same (graft (graft G H) J) (graft (graft G J) H) := by
  refine ⟨⟨switch G H J,?_⟩,rfl⟩
  intro a b
  refine ⟨fun h => ?_, switch_adj⟩
  have hs := switch_adj (G:=G) (H:=J) (J:=H) h
  have he (x : (graft (graft G H) J).V) : switch G J H (switch G H J x) = x := by
    rcases x with (x|x)|x <;> rfl
  rwa [he,he] at hs


/-- Extract a prescribed child, independently of the enumeration used to graft. -/
theorem Realizes.extract (h : Realizes G x) :
    ∀ (y : RTree) (s : Multiset RTree), x = node (y ::ₘ s) →
      ∃ A B, Realizes A (node s) ∧ Realizes B y ∧ Same G (graft A B) := by
  induction h with
  | single =>
    intro y s e
    have h := congrArg children e
    simp at h
  | @attach G H l z hg hh ih _ =>
    intro y s e
    have hs := congrArg children e
    rw [children_node,children_node] at hs
    rcases Multiset.cons_eq_cons.mp hs with ⟨rfl,rfl⟩|⟨_,m,rfl,rfl⟩
    · exact ⟨_,_,hg,hh,Same.refl _⟩
    obtain ⟨A,B,ha,hb,hs⟩ := ih y m rfl
    exact ⟨_,_,.attach ha hh,hb,(hs.attach (Same.refl H)).trans (Same.swap ..)⟩

theorem Realizes.unique (h : Realizes G x) (h' : Realizes H x) : Same G H := by
  induction h generalizing H with
  | single =>
    have hr : ∀ A t, Realizes A t → t = node 0 → Same leaf A := by
      intro A t ht he
      cases ht with
      | single => exact Same.refl _
      | attach _ _ => have h := congrArg children he; simp at h
    exact hr _ _ h' rfl
  | @attach G J s y _ _ ih ij =>
    obtain ⟨A,B,ha,hb,hs⟩ := h'.extract y s rfl
    exact ((ih ha).attach (ij hb)).trans hs.symm

variable {V W : Type} {F : SimpleGraph V} {U : SimpleGraph W} {v : V} {u : W}

theorem Represents.iso (h : Represents F v x) (h' : Represents U u x) :
    ∃ e : F ≃g U, e v = u := by
  obtain ⟨G,hg,a,rfl⟩ := h
  obtain ⟨H,hh,b,rfl⟩ := h'
  obtain ⟨c,hc⟩ := hg.unique hh
  refine ⟨RelIso.trans (RelIso.trans a.symm c) b,?_⟩
  change b (c (a.toEquiv.symm (a.toEquiv G.root))) = b _
  rw [Equiv.symm_apply_apply,hc]

variable [Fintype V] [Fintype W]

/-- A graph-level rooted invariant, without a chosen order of the branches. -/
theorem cutP_eq_iff_iso (hF : F.IsTree) (hU : U.IsTree) :
    cutP F v = cutP U u ↔ ∃ e : F ≃g U, e v = u := by
  constructor
  · obtain ⟨x,hx⟩ := from_graph F v hF
    obtain ⟨y,hy⟩ := from_graph U u hU
    rw [hx.agrees.2.2.1,hy.agrees.2.2.1]
    intro he
    cases P_injective he
    exact hx.iso hy
  rintro ⟨e,rfl⟩
  exact iso_P e v

end StanleyM3.Cuts
