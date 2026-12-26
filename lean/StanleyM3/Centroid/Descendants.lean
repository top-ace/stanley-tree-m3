module
public import StanleyM3.Polynomials
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Proper descendants are a multiset of rooted trees. Their order counts
are precisely the single-variable coefficients of the root-omitted polynomial. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Centroid

open RTree MvPolynomial

/-- Fold the tree and its proper descendants together, retaining multiplicity. -/
def descStep (s : Multiset (RTree × Multiset RTree)) : RTree × Multiset RTree :=
  (node (s.map Prod.fst), s.map Prod.fst + (s.map Prod.snd).join)

def descendants (x : RTree) : Multiset RTree := (fold descStep x).2

theorem desc_fst (x : RTree) : (fold descStep x).1 = x := by
  induction x using RTree.induction with
  | h s ih =>
    rw [fold_node]
    change node ((s.map (fold descStep)).map Prod.fst) = node s
    rw [Multiset.map_map]
    exact congrArg node ((Multiset.map_congr (g := id) rfl ih).trans (Multiset.map_id _))

theorem descendants_node (s : Multiset RTree) :
    descendants (node s) = s + s.bind descendants := by
  rw [descendants, fold_node]
  simp only [descStep, Multiset.map_map, Function.comp_def]
  simp only [desc_fst, Multiset.map_id']
  rfl

theorem descendants_eq (x : RTree) :
    descendants x = x.children + x.children.bind descendants := by
  simpa only [node_children] using descendants_node x.children

variable {x y z : RTree}

theorem child_mem (hy : y ∈ x.children) : y ∈ descendants x := by
  rw [descendants_eq]
  exact Multiset.mem_add.mpr (.inl hy)

theorem below_child (hy : y ∈ x.children) (hz : z ∈ descendants y) : z ∈ descendants x := by
  rw [descendants_eq]
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_bind.mpr ⟨y, hy, hz⟩))

theorem descendant_lt (hy : y ∈ descendants x) : y.order < x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [descendants_node, Multiset.mem_add] at hy
    have lt {z : RTree} (hz : z ∈ s) : z.order < (node s).order :=
      child_lt (by rwa [children_node])
    rcases hy with h | h
    · exact lt h
    obtain ⟨z, hz, h⟩ := Multiset.mem_bind.mp h
    exact (ih z hz h).trans (lt hz)

theorem card_descendants (x : RTree) : (descendants x).card + 1 = x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [descendants_node, Multiset.card_add, order_node]
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons z s h =>
      have hz := ih z (Multiset.mem_cons_self ..)
      have hs := h fun w hw => ih w (Multiset.mem_cons_of_mem hw)
      rw [Multiset.card_cons, Multiset.cons_bind, Multiset.card_add, total_cons]
      omega

theorem constant_layer (f : R) (i : ℕ) :
    constantCoeff (layer f i) = if i = 0 then constantCoeff f else 0 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    cases i <;> simp [layer, wt, Polynomial.algebraMap_apply, algebraMap_eq]
  | add a b ha hb =>
    rw [show layer (a + b) i = layer a i + layer b i by simp [layer], map_add, ha, hb, map_add]
    split <;> simp
  | mul_X a k _ =>
    rw [layer_mul_p]
    split <;> simp [p]

theorem constant_P (x : RTree) : constantCoeff x.P = 1 := by
  simpa [P_zero] using (constant_layer x.P 0).symm

theorem constant_U (x : RTree) : constantCoeff x.U = 0 := by
  simp [U, complete, p]

theorem constant_Q (x : RTree) : constantCoeff x.Q = 1 := by
  rw [Q_eq, map_add, constant_P, constant_U, add_zero]

theorem single_deriv (f : R) (j : ℕ) :
    constantCoeff (pderiv j f) = f.coeff (Finsupp.single j 1) := by
  rw [constantCoeff_eq, coeff_pderiv]
  simp

theorem single_mul (f g : R) (j : ℕ) :
    (f * g).coeff (Finsupp.single j 1) =
      f.coeff (Finsupp.single j 1) * constantCoeff g +
      constantCoeff f * g.coeff (Finsupp.single j 1) := by
  rw [← single_deriv, pderiv_mul, map_add, map_mul, map_mul, single_deriv, single_deriv]

theorem coeff_U (x : RTree) (j : ℕ) :
    x.U.coeff (Finsupp.single j 1) = if j = x.order then 1 else 0 := by
  rw [U, complete, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr x.order_pos)]
  · simp [P_zero, p, eq_comm]
  intro i _ hi
  rw [single_mul, constant_layer, ite_eq_right hi, mul_zero, constantCoeff_X, zero_mul, add_zero]

theorem coeff_P (x : RTree) (j : ℕ) :
    x.P.coeff (Finsupp.single j 1) = (((descendants x).map order).count j : ℚ) := by
  induction x using RTree.induction with
  | h s ih =>
    rw [descendants_node, P_node, Multiset.map_add, Multiset.count_add]
    induction s using Multiset.induction_on with
    | empty => rw [forest_zero, ← single_deriv]; simp
    | @cons z s h =>
      have hz := ih z (Multiset.mem_cons_self ..)
      have hs := h fun w hw => ih w (Multiset.mem_cons_of_mem hw)
      have hf : constantCoeff (forest s) = 1 := by simpa using constant_P (node s)
      rw [forest_cons, single_mul, constant_Q, hf, Q_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hz,
        coeff_U, hs, Multiset.map_cons, Multiset.count_cons, Multiset.cons_bind,
        Multiset.map_add, Multiset.count_add]
      split <;> simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring

theorem coeff_Q (x : RTree) (j : ℕ) :
    x.Q.coeff (Finsupp.single j 1) = (((x ::ₘ descendants x).map order).count j : ℚ) := by
  rw [Q_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_P, coeff_U, Multiset.map_cons, Multiset.count_cons]
  split <;> simp

end StanleyM3.Centroid
