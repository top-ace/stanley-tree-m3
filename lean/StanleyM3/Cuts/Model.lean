module
public import StanleyM3.Cuts.Components

@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

/-- Edge indices distinguish actual copies, including isomorphic branches.
For realizations of trees we prove that these indices biject with the
graph's ordinary unordered edges. -/
structure Model where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  root : V
  src : E → V
  dst : E → V
  proper : ∀ e, src e ≠ dst e

attribute [instance] Model.fv Model.fe

abbrev leaf : Model where
  V := Unit
  E := Empty
  root := ()
  src := Empty.elim
  dst := Empty.elim
  proper e := e.elim

abbrev graft (G H : Model) : Model where
  V := G.V ⊕ H.V
  E := Option (G.E ⊕ H.E)
  root := Sum.inl G.root
  src
    | none => Sum.inl G.root
    | some (.inl e) => Sum.inl (G.src e)
    | some (.inr e) => Sum.inr (H.src e)
  dst
    | none => Sum.inr H.root
    | some (.inl e) => Sum.inl (G.dst e)
    | some (.inr e) => Sum.inr (H.dst e)
  proper e := by
    rcases e with _|e|e
    · simp
    · exact fun h => G.proper e (Sum.inl.inj h)
    · exact fun h => H.proper e (Sum.inr.inj h)

abbrev Mask (G : Model) := G.E → Bool
def edge (G : Model) (e : G.E) : Sym2 G.V := s(G.src e,G.dst e)
def kept (G : Model) (A : Mask G) := fromEdgeSet (edge G '' {e | A e = true})
def whole (G : Model) := kept G (fun _ => true)

variable {G H : Model} {A : Mask G} {B : Mask H} {b : Bool}
def combine (b : Bool) (A : Mask G) (B : Mask H) : Mask (graft G H)
  | none => b
  | some (.inl e) => A e
  | some (.inr e) => B e

def masks (G H : Model) : (Bool × Mask G × Mask H) ≃ Mask (graft G H) where
  toFun x := combine x.1 x.2.1 x.2.2
  invFun f := (f none,fun e => f (some (.inl e)),fun e => f (some (.inr e)))
  left_inv _ := rfl
  right_inv f := by funext i; rcases i with _|e|e <;> rfl

theorem active {e : G.E} (h : A e = true) : (kept G A).Adj (G.src e) (G.dst e) :=
  (fromEdgeSet_adj _).mpr ⟨⟨e,h,rfl⟩,G.proper e⟩

theorem reachable_ind {x y : G.V} {P : G.V → G.V → Prop}
    (refl : ∀ v, P v v) (symm : ∀ {a b}, P a b → P b a)
    (trans : ∀ {a b c}, P a b → P b c → P a c)
    (step : ∀ e, A e = true → P (G.src e) (G.dst e))
    (h : (kept G A).Reachable x y) : P x y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact refl _
  | tail _ he ih =>
    apply trans ih
    obtain ⟨⟨e,h,e'⟩,_⟩ := (fromEdgeSet_adj _).mp he
    rcases Sym2.eq_iff.mp e' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [← h₁,← h₂]; exact step e h
    rw [← h₁,← h₂]; exact symm (step e h)

theorem move_reach (f : G.V → H.V)
    (step : ∀ e, A e = true → (kept H B).Reachable (f (G.src e)) (f (G.dst e)))
    {x y : G.V} (h : (kept G A).Reachable x y) : (kept H B).Reachable (f x) (f y) :=
  reachable_ind (P := fun x y => (kept H B).Reachable (f x) (f y)) (fun _ => .rfl)
    (fun h => h.symm) (fun h h' => h.trans h') step h


abbrev joined (b : Bool) (A : Mask G) (B : Mask H) := kept (graft G H) (combine b A B)

abbrev left (G H : Model) (x : G.V) : (graft G H).V := Sum.inl x
abbrev right (G H : Model) (x : H.V) : (graft G H).V := Sum.inr x

def retrL (G H : Model) : (graft G H).V → G.V := Sum.elim id (fun _ => G.root)
def retrR (G H : Model) : (graft G H).V → H.V := Sum.elim (fun _ => H.root) id

theorem projectL {x y} (h : (joined b A B).Reachable x y) :
    (kept G A).Reachable (retrL G H x) (retrL G H y) := by
  refine move_reach _ ?_ h
  intro i hi
  rcases i with _|e|e
  · exact .rfl
  · exact (active (G := G) (A := A) (e := e) hi).reachable
  exact .rfl

theorem projectR {x y} (h : (joined b A B).Reachable x y) :
    (kept H B).Reachable (retrR G H x) (retrR G H y) := by
  refine move_reach _ ?_ h
  intro i hi
  rcases i with _|e|e
  · exact .rfl
  · exact .rfl
  exact (active (G := H) (A := B) (e := e) hi).reachable

theorem insideL {x y} :
    (joined b A B).Reachable (left G H x) (left G H y) ↔ (kept G A).Reachable x y := by
  refine ⟨fun h => projectL h,move_reach _ ?_⟩
  intro e he
  exact (active (G := graft G H) (A := combine b A B) (e := some (.inl e)) he).reachable

theorem insideR {x y} :
    (joined b A B).Reachable (right G H x) (right G H y) ↔ (kept H B).Reachable x y := by
  refine ⟨fun h => projectR h,move_reach _ ?_⟩
  intro e he
  exact (active (G := graft G H) (A := combine b A B) (e := some (.inr e)) he).reachable

theorem across {x y} :
    (joined b A B).Reachable (left G H x) (right G H y) ↔
      b = true ∧ (kept G A).Reachable x G.root ∧ (kept H B).Reachable H.root y := by
  constructor
  · intro h
    refine ⟨?_,projectL h,projectR h⟩
    by_contra hb
    let tag : (graft G H).V → Bool := Sum.elim (fun _ => false) (fun _ => true)
    have hh : tag (left G H x) = tag (right G H y) := by
      refine reachable_ind (P := fun x y => tag x = tag y) (fun _ => rfl)
        (fun e => e.symm) (fun e e' => e.trans e') ?_ h
      intro i hi
      rcases i with _|e|e
      · exact (hb hi).elim
      · rfl
      rfl
    exact Bool.false_ne_true hh
  rintro ⟨h,h₁,h₂⟩
  have ht := (active (G := graft G H) (A := combine b A B) (e := none) h).reachable
  exact (insideL.mpr h₁).trans (ht.trans (insideR.mpr h₂))

end StanleyM3.Cuts
