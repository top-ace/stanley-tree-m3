module
public import StanleyM3.Centroid.Descendants
public import StanleyM3.Connected.Layers

/-! Single-edge counts and their universal packing bound. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree Centroid

variable {x y z : RTree} {s : Multiset RTree} {j k v w : ℕ}

def countOrder (s : Multiset RTree) (j : ℕ) : ℕ := (s.map order).count j

def number (x : RTree) (j : ℕ) : ℕ := countOrder (descendants x) j

def below (x : RTree) : Multiset RTree := x ::ₘ descendants x

theorem descendants_bind (s : Multiset RTree) :
    descendants (node s) = s.bind below := by
  rw [descendants_node]
  have h := (Multiset.bind_cons s id descendants).symm
  rw [Multiset.map_id] at h
  exact h

theorem desc_cons (x : RTree) (s : Multiset RTree) :
    descendants (node (x ::ₘ s)) = below x + descendants (node s) := by
  rw [descendants_bind, descendants_bind, Multiset.cons_bind]

theorem count_add (s t : Multiset RTree) (j : ℕ) :
    countOrder (s + t) j = countOrder s j + countOrder t j := by
  simp [countOrder]

theorem count_below (x : RTree) (j : ℕ) :
    countOrder (below x) j = number x j + if j = x.order then 1 else 0 := by
  simp [number, below, countOrder, Multiset.count_cons]

theorem number_cons (x : RTree) (s : Multiset RTree) (j : ℕ) :
    number (node (x ::ₘ s)) j = countOrder (below x) j + number (node s) j := by
  rw [number, desc_cons, count_add]
  rfl

theorem number_zero (j : ℕ) : number (node 0) j = 0 := by
  simp [number, countOrder, descendants_node]

theorem number_pos : 0 < number x j ↔ ∃ y ∈ descendants x, y.order = j :=
  Multiset.count_pos.trans Multiset.mem_map

theorem number_eq_zero (h : x.order ≤ j) : number x j = 0 := by
  by_contra! hz
  obtain ⟨y, hy, rfl⟩ := number_pos.mp (Nat.pos_of_ne_zero hz)
  exact (descendant_lt hy).not_ge h

theorem packing (x : RTree) (j : ℕ) : number x j * j < x.order := by
  induction x using RTree.induction with
  | h s ih =>
    induction s using Multiset.induction_on with
    | empty => rw [number_zero, zero_mul]; exact order_pos _
    | @cons z s h =>
      have hz := ih z (Multiset.mem_cons_self ..)
      have hs := h fun w hw => ih w (Multiset.mem_cons_of_mem hw)
      rw [number_cons, count_below, order_node, total_cons, Nat.add_mul]
      rw [order_node] at hs
      split
      · next he =>
        rw [number_eq_zero he.symm.le, zero_add, one_mul]
        omega
      rw [add_zero]
      omega

theorem at_most_one (hj : x.order ≤ 2 * j) : number x j ≤ 1 := by
  by_contra! h
  have h' := Nat.mul_le_mul_right j (show 2 ≤ number x j from h)
  exact (packing x j).not_ge (hj.trans h')

theorem number_coeff (x : RTree) (j : ℕ) :
    x.P.coeff (Finsupp.single j 1) = (number x j : ℚ) := coeff_P x j

theorem layer_number (x : RTree) (j : ℕ) :
    (layer x.P j).coeff (Finsupp.single j 1) = (number x j : ℚ) := by
  rw [← single_deriv, Connected.pderiv_layer, ite_eq_left le_rfl, Nat.sub_self,
    constant_layer, ite_eq_left rfl, single_deriv, number_coeff]

theorem common_layer_number (he : number x j = number y j) :
    (layer x.P j).coeff (Finsupp.single j 1) = (layer y.P j).coeff (Finsupp.single j 1) := by
  rw [layer_number, layer_number, he]

end StanleyM3.Path
