module
public import StanleyM3.Cuts.Model

@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G H : Model} {A : Mask G} {B : Mask H} {b : Bool}

def inL (G H : Model) : Finset G.V ↪ Finset (graft G H).V :=
  ⟨Finset.map Function.Embedding.inl, map_injective _⟩
def inR (G H : Model) : Finset H.V ↪ Finset (graft G H).V :=
  ⟨Finset.map Function.Embedding.inr, map_injective _⟩

def side (b : Bool) (B : Mask H) :=
  if b then others (kept H B) H.root else blocks (kept H B)

theorem side_mem {c : Finset H.V} : c ∈ side b B ↔
    ∃ y, (b = true → ¬(kept H B).Reachable y H.root) ∧ block (kept H B) y = c := by
  cases b <;> simp [side,mem_others,mem_blocks]

theorem left_block {x : G.V} (hx : ¬(kept G A).Reachable x G.root) :
    block (joined b A B) (left G H x) = inL G H (block (kept G A) x) := by
  ext z
  rcases z with u|v
  · rw [mem_block,insideL]
    simp [inL,Finset.mem_map]
  rw [mem_block,across]
  simp [inL,hx,Finset.mem_map]

theorem right_block {y : H.V} (hy : b = true → ¬(kept H B).Reachable y H.root) :
    block (joined b A B) (right G H y) = inR G H (block (kept H B) y) := by
  ext z
  rcases z with u|v
  · rw [mem_block,reachable_comm,across]
    simp [inR,Finset.mem_map]
    exact fun h _ hv => hy h hv.symm
  rw [mem_block,insideR]
  simp [inR,Finset.mem_map]

theorem right_omit {y : H.V} :
    ¬(joined b A B).Reachable (right G H y) (left G H G.root) ↔
    (b = true → ¬(kept H B).Reachable y H.root) := by
  rw [reachable_comm,across]
  simp [reachable_comm (G := kept H B) (u := H.root) (v := y)]

theorem other_union (b : Bool) (A : Mask G) (B : Mask H) :
    others (joined b A B) (left G H G.root) =
      (others (kept G A) G.root).map (inL G H) ∪ (side b B).map (inR G H) := by
  ext c
  rw [mem_others,mem_union,mem_map,mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases x with x|y
    · have h : ¬(kept G A).Reachable x G.root := mt insideL.mpr hx
      exact Or.inl ⟨_,mem_others.mpr ⟨x,h,rfl⟩,(left_block h).symm⟩
    have h := right_omit.mp hx
    exact Or.inr ⟨_,side_mem.mpr ⟨y,h,rfl⟩,(right_block h).symm⟩
  rintro (⟨d,hd,rfl⟩|⟨d,hd,rfl⟩)
  · obtain ⟨x,hx,rfl⟩ := mem_others.mp hd
    exact ⟨left G H x,mt insideL.mp hx,left_block hx⟩
  obtain ⟨y,hy,rfl⟩ := side_mem.mp hd
  exact ⟨right G H y,right_omit.mpr hy,right_block hy⟩

theorem other_disjoint (b : Bool) (A : Mask G) (B : Mask H) :
    Disjoint ((others (kept G A) G.root).map (inL G H)) ((side b B).map (inR G H)) := by
  apply Finset.disjoint_left.mpr
  intro c hc hc'
  obtain ⟨d,hd,rfl⟩ := mem_map.mp hc
  obtain ⟨e,_,he⟩ := mem_map.mp hc'
  obtain ⟨x,_,rfl⟩ := mem_others.mp hd
  have hm : left G H x ∈ inL G H (block (kept G A) x) := by simp [left,inL,Finset.mem_map]
  rw [← he] at hm
  simp [left,inR,Finset.mem_map] at hm

theorem mon_join (b : Bool) (A : Mask G) (B : Mask H) :
    mon (others (joined b A B) (left G H G.root)) =
      mon (others (kept G A) G.root) * mon (side b B) := by
  rw [other_union,mon,prod_union (other_disjoint b A B),prod_map,prod_map]
  simp [inL,inR,mon]


def partialSum (G : Model) : R := ∑ A : Mask G, mon (others (kept G A) G.root)
def fullSum (G : Model) : R := ∑ A : Mask G, mon (blocks (kept G A))

theorem restore (G : Model) : complete (Fintype.card G.V) (partialSum G) = fullSum G := by
  rw [partialSum,complete_sum,fullSum]
  exact sum_congr rfl fun _ _ => complete_mon _ _

theorem graft_sum (G H : Model) :
    partialSum (graft G H) = partialSum G * (partialSum H + fullSum H) := by
  let : DecidableEq (graft G H).E := Classical.typeDecidableEq _
  rw [partialSum]
  let F := fun A : Mask (graft G H) => mon (others (kept (graft G H) A) (graft G H).root)
  refine (Equiv.sum_comp (masks G H) F).symm.trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_prod_type]
  change (∑ A : Mask G, ∑ B : Mask H, mon (others (joined true A B) (left G H G.root))) +
    (∑ A : Mask G, ∑ B : Mask H, mon (others (joined false A B) (left G H G.root))) = _
  rw [mul_add,partialSum,partialSum,fullSum,Finset.sum_mul,Finset.sum_mul]
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun b _ => mon_join true a b
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun b _ => mon_join false a b

theorem leaf_sum : partialSum leaf = 1 := by
  have he (A : Mask leaf) : others (kept leaf A) leaf.root = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro c hc
    obtain ⟨v,hv,_⟩ := mem_others.mp hc
    exact hv ((Subsingleton.elim leaf.root v) ▸ (Reachable.rfl (G := kept leaf A) (u := leaf.root)))
  have hu : Unique (Mask leaf) :=
    ⟨⟨fun _ => true⟩,fun a => by funext i; exact i.elim⟩
  simp [partialSum,he,mon]

end StanleyM3.Cuts
