module
public import StanleyM3.Cuts.FromGraph
public import Mathlib.Data.Multiset.Lattice

/-! Single-edge splits and centroid vertices in an arbitrary finite simple tree.
The two endpoint components are taken in the actual graph after deleting the edge. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Centroid

open SimpleGraph Finset Cuts
open scoped Classical

variable {V : Type} [Fintype V] {F : SimpleGraph V} {u v w x y z : V}

/-- The component at the second endpoint after deleting the edge. -/
def branch (F : SimpleGraph V) (u v : V) : Finset V :=
  block (F.deleteEdges {s(u,v)}) v

/-- Smaller component size for an unordered edge. -/
def split (F : SimpleGraph V) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => min (branch F u v).card (branch F v u).card,
    fun _ _ => min_comm ..⟩

theorem split_mk (F : SimpleGraph V) (u v : V) :
    split F s(u,v) = min (branch F u v).card (branch F v u).card := rfl

/-- One entry for each edge, including repetitions of the same order. -/
def splits (F : SimpleGraph V) : Multiset ℕ := F.edgeFinset.val.map (split F)
def a (F : SimpleGraph V) : ℕ := (splits F).sup
def m (F : SimpleGraph V) : ℕ := (splits F).count (a F)
def c (F : SimpleGraph V) : ℕ := ((splits F).filter (· < a F)).sup

/-- Every branch at the vertex has order at most half the total order. -/
def IsCentroid (F : SimpleGraph V) (u : V) : Prop :=
  ∀ v, F.Adj u v → 2 * (branch F u v).card ≤ Fintype.card V

theorem count_splits (F : SimpleGraph V) (j : ℕ) :
    (splits F).count j = (F.edgeFinset.filter fun e => j = split F e).card := by
  rw [splits, Multiset.count_map]
  rfl

theorem split_mem {e : Sym2 V} (he : e ∈ F.edgeSet) : split F e ∈ splits F :=
  Multiset.mem_map.mpr ⟨e, mem_edgeFinset.mpr he, rfl⟩

theorem split_le {e : Sym2 V} (he : e ∈ F.edgeSet) : split F e ≤ a F :=
  Multiset.le_sup (split_mem he)

theorem mem_branch : z ∈ branch F x y ↔ (F.deleteEdges {s(x,y)}).Reachable y z :=
  mem_block

theorem tip_mem (F : SimpleGraph V) (x y : V) : y ∈ branch F x y :=
  mem_branch.mpr .rfl

theorem branch_pos (F : SimpleGraph V) (x y : V) : 0 < (branch F x y).card :=
  card_pos.mpr ⟨y, tip_mem ..⟩

theorem a_pos (_hF : F.IsTree) (hm : 3 ≤ m F) : 0 < a F := by
  have hm' : a F ∈ splits F := Multiset.count_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hm)
  obtain ⟨e, _, he⟩ := Multiset.mem_map.mp hm'
  rw [← he]
  induction e using Sym2.inductionOn with
  | _ x y => exact lt_min (branch_pos ..) (branch_pos ..)

theorem c_lt (hF : F.IsTree) (hm : 3 ≤ m F) : c F < a F := by
  have ha := a_pos hF hm
  suffices c F ≤ a F - 1 by omega
  exact Multiset.sup_le.mpr fun _ hj => Nat.le_sub_one_of_lt (Multiset.mem_filter.mp hj).2

theorem base_notMem (hF : F.IsTree) (hxy : F.Adj x y) : x ∉ branch F x y := by
  have hn := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hF.isAcyclic hxy)
  exact fun h => hn (mem_branch.mp h).symm

theorem opposite (hF : F.IsTree) (hxy : F.Adj x y) :
    u ∈ branch F y x ↔ u ∉ branch F x y := by
  rw [mem_branch, mem_branch, Sym2.eq_swap (a := y) (b := x)]
  refine ⟨fun hx hy => base_notMem hF hxy (mem_branch.mpr (hy.trans hx.symm)), ?_⟩
  exact fun h => (fork hF.connected x y u).resolve_right h

theorem branches_ne (hF : F.IsTree) (hxy : F.Adj x y) :
    branch F x y ≠ branch F y x := by
  intro h
  exact base_notMem hF hxy (h.symm ▸ tip_mem F y x)

theorem blocks_pair (hF : F.IsTree) (_hxy : F.Adj x y) :
    blocks (F.deleteEdges {s(x,y)}) = {branch F x y, branch F y x} := by
  ext d
  rw [mem_blocks, mem_insert, mem_singleton]
  unfold branch
  rw [Sym2.eq_swap (a := y) (b := x)]
  constructor
  · rintro ⟨w, rfl⟩
    rcases fork hF.connected x y w with hx | hy
    · exact Or.inr (eq_block.mpr hx.symm)
    · exact Or.inl (eq_block.mpr hy.symm)
  rintro (rfl | rfl)
  · exact ⟨y, rfl⟩
  · exact ⟨x, rfl⟩

theorem branch_add (hF : F.IsTree) (hxy : F.Adj x y) :
    (branch F x y).card + (branch F y x).card = Fintype.card V := by
  have h := size_blocks (F.deleteEdges {s(x,y)})
  rw [blocks_pair hF hxy, sum_insert (by simpa using branches_ne hF hxy), sum_singleton] at h
  exact h

theorem others_single (hF : F.IsTree) (hxy : F.Adj x y) (hu : u ∉ branch F x y) :
    others (F.deleteEdges {s(x,y)}) u = {branch F x y} := by
  have h : block (F.deleteEdges {s(x,y)}) u = branch F y x := by
    unfold branch
    rw [Sym2.eq_swap (a := y) (b := x)]
    exact eq_block.mpr ((fork hF.connected x y u).resolve_right (mt mem_branch.mpr hu)).symm
  rw [others, h, blocks_pair hF hxy]
  ext d
  simp only [mem_erase, mem_insert, mem_singleton]
  exact ⟨fun hd => hd.2.resolve_right hd.1, fun he =>
    ⟨he ▸ branches_ne hF hxy, Or.inl he⟩⟩

theorem orient (hF : F.IsTree) (u : V) {e : Sym2 V} (he : e ∈ F.edgeSet) :
    ∃ x y, F.Adj x y ∧ e = s(x,y) ∧ u ∉ branch F x y := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy := F.mem_edgeSet.mp he
    by_cases h : u ∈ branch F x y
    · exact ⟨y, x, hxy.symm, Sym2.eq_swap, (opposite hF hxy.symm).mp h⟩
    exact ⟨x, y, hxy, rfl, h⟩

end StanleyM3.Centroid
