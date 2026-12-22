module
public import Mathlib.Data.QPF.Univariate.Basic
public import Mathlib.Data.Multiset.Functor
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! Finite unordered rooted trees, with multiplicity, as the initial
algebra of the multiset functor. The chosen enumeration is only used to
represent bags in the polynomial functor, never as a label on a tree. -/
@[expose] public section
noncomputable section
namespace StanleyM3

scoped instance bagQPF : QPF Multiset where
  toFunctor := Multiset.functor
  P := ⟨ℕ, Fin⟩
  abs a := ↑(List.ofFn a.2)
  repr s := ⟨s.toList.length, s.toList.get⟩
  abs_repr s := by rw [List.ofFn_get, Multiset.coe_toList]
  abs_map f a := by
    rcases a with ⟨n, g⟩
    change (↑(List.ofFn (f ∘ g)) : Multiset _) = Multiset.map f ↑(List.ofFn g)
    simp

def RTree := QPF.Fix Multiset

namespace RTree

def node (s : Multiset RTree) : RTree := QPF.Fix.mk s
def children (x : RTree) : Multiset RTree := QPF.Fix.dest x
def fold {α : Type} (op : Multiset α → α) : RTree → α := QPF.Fix.rec op

@[simp] theorem children_node (s : Multiset RTree) : (node s).children = s :=
  QPF.Fix.dest_mk s

@[simp] theorem node_children (x : RTree) : node x.children = x :=
  QPF.Fix.mk_dest x

@[simp] theorem fold_node {α : Type} (op : Multiset α → α) (s : Multiset RTree) :
    fold op (node s) = op (s.map (fold op)) := QPF.Fix.rec_eq op s

@[elab_as_elim] theorem induction {motive : RTree → Prop}
    (h : ∀ s : Multiset RTree, (∀ y ∈ s, motive y) → motive (node s)) (x : RTree) :
    motive x := by
  refine QPF.Fix.ind (F := Multiset) motive (fun s hs => h s ?_) x
  obtain ⟨t, ht⟩ := hs
  change t.map Subtype.val = s at ht
  rw [← ht]
  intro y hy
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hy
  exact z.property

def order : RTree → ℕ := fold (fun s => s.sum + 1)
def total (s : Multiset RTree) : ℕ := (s.map order).sum

@[simp] theorem order_node (s : Multiset RTree) : (node s).order = total s + 1 :=
  fold_node _ s

theorem order_pos (x : RTree) : 0 < x.order := by
  rw [← node_children x, order_node]
  exact Nat.zero_lt_succ _

@[simp] theorem total_zero : total 0 = 0 := by simp [total]
@[simp] theorem total_cons (x : RTree) (s : Multiset RTree) :
    total (x ::ₘ s) = x.order + total s := by simp [total]

theorem order_le_total {x : RTree} {s : Multiset RTree} (hx : x ∈ s) :
    x.order ≤ total s := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [total_cons]
  exact Nat.le_add_right _ _

theorem child_lt {x y : RTree} (hy : y ∈ x.children) : y.order < x.order := by
  have h := order_le_total hy
  have e := order_node x.children
  rw [node_children] at e
  omega

end RTree
end StanleyM3
