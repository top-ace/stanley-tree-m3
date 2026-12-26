module
public import StanleyM3.Path.Recovery
public import StanleyM3.M3.Layers
public import Mathlib.Algebra.Module.LinearMap.Rat

/-! The product along a path omits every path child. Rebuilding above a
given last segment is an explicit rational linear map on its polynomial. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree M3 Polynomial

variable {x y z w : RTree} {p q : List RTree} {i j k d L : ℕ}

def off : List RTree → R
  | [] => 1
  | w :: p => w.P * off p

def product (x : RTree) (j : ℕ) := off (route x j)

theorem off_append (p q : List RTree) : off (p ++ q) = off p * off q := by
  induction p <;> simp [off, *, mul_assoc]

theorem off_zero (p : List RTree) : layer (off p) 0 = 1 := by
  induction p with
  | nil => simp [off, layer]
  | cons w p ih =>
    rw [off, layer, map_mul, coeff_mul]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    change layer w.P 0 * layer (off p) 0 = _
    rw [P_zero, ih, one_mul]

theorem off_start (p : List RTree) : Starts 0 (off p) :=
  starts_zero.mpr (by rw [off_zero]; exact one_ne_zero)

theorem product_zero (x : RTree) (j : ℕ) : layer (product x j) 0 = 1 :=
  off_zero _

theorem SameThrough.product_eq (h : SameThrough x y L) (hj : j ≤ L) (hb : 2*j ≤ x.order) :
    product x j = product y j := by rw [product, product, h.route_eq hj hb]

theorem truncate_Q (x : RTree) : Agree x.order x.Q x.P := by
  intro i hi
  rw [layer, wt_Q, coeff_add, coeff_C_mul_X_pow, ite_eq_right hi.ne, add_zero]
  rfl

/-- Keeping all the path edges is valid through every weight below
the order of the subtree at the bottom of the path. -/
theorem truncate_path (p : List RTree) (x : RTree) :
    Agree x.order (plug p x).P (off p * x.P) := by
  induction p with
  | nil => simp [plug, off, Agree.refl]
  | cons w p ih =>
    have h := (truncate_Q (plug p x)).mono (show x.order ≤ (plug p x).order by
      rw [order_plug]; omega)
    rw [plug, P_link, off, mul_assoc]
    exact (Agree.refl _ _).mul (h.trans ih)

theorem remove_path (h : Present x j) :
    Agree (x.order - j) x.P (product x j * (lower x j).P) := by
  have ht := truncate_path (route x j) (lower x j)
  rw [h.spec.2] at ht
  have := h.add_order
  exact ht.mono (by omega)

/-- Equation (correctpath), with the segment and its attachment point. -/
theorem correctpath (hc : Consecutive x i j) (hb : i + j ≤ x.order) :
    ∃ w, lower x i = link w (lower x j) ∧ w.order = j-i ∧
      upper x j = plug (route x i) w ∧
      Agree (j-i) (upper x j).P (product x i * w.P) ∧ layer (product x i) 0 = 1 := by
  obtain ⟨w, _, hw, ho, he⟩ := segment hc hb
  exact ⟨w, hw, ho, he, by rw [he, ← ho]; exact truncate_path _ _, product_zero ..⟩

theorem same_prefix (p : List RTree) (ho : x.order = y.order) (hk : k ≤ x.order) :
    Agree k (plug p x).P (plug p y).P ↔ Agree k x.P y.P := by
  have hx := (truncate_path p x).mono hk
  have hy := (truncate_path p y).mono (hk.trans_eq ho)
  constructor
  · intro h
    have he := (hx.symm.trans h).trans hy
    rw [mul_comm (off p), mul_comm (off p)] at he
    exact he.cancel (off_start _)
  intro h
  exact (hx.trans ((Agree.refl _ _).mul h)).trans hy.symm

theorem restore_segment (p : List RTree) (ho : x.order = y.order)
    (he : Agree x.order (plug p x).P (plug p y).P) : x = y :=
  P_injective (((same_prefix p ho le_rfl).mp he).eq_of_bound x.P_degree
    (y.P_degree.trans_eq ho.symm))

/-- One upward step, when the current lower tree has order n. -/
def raiseMap (w : RTree) (n : ℕ) : R →+ R where
  toFun f := w.P * (f + complete n f)
  map_zero' := by simp [complete, layer]
  map_add' f g := by
    have he : complete n (f+g) = complete n f + complete n g := by
      simp [complete, layer, mul_add, Finset.sum_add_distrib]
    rw [he]
    ring

def rebuild : List RTree → ℕ → R →+ R
  | [], _ => AddMonoidHom.id _
  | w :: p, n => (raiseMap w (span p + n)).comp (rebuild p n)

def returnMap (p : List RTree) (n : ℕ) : R →ₗ[ℚ] R := (rebuild p n).toRatLinearMap

theorem rebuild_P (p : List RTree) (x : RTree) :
    rebuild p x.order x.P = (plug p x).P := by
  induction p with
  | nil => rfl
  | cons w p ih =>
    rw [rebuild, AddMonoidHom.comp_apply, ih, plug, P_link, Q_eq, U, order_plug]
    rfl

theorem return_P (p : List RTree) (x : RTree) :
    returnMap p x.order x.P = (plug p x).P := rebuild_P p x

theorem return_layers (p : List RTree) (x : RTree) :
    (plug p x).P = ∑ i ∈ Finset.range x.order, returnMap p x.order (layer x.P i) := by
  rw [← map_sum, ← StanleyM3.expand x.P_degree, return_P]

theorem return_upper (hc : Consecutive x i j) (hb : i + j ≤ x.order) :
    ∃ w, lower x i = link w (lower x j) ∧ w.order = j-i ∧
      (upper x j).P = returnMap (route x i) (j-i) w.P := by
  obtain ⟨w, _, hw, ho, he⟩ := segment hc hb
  exact ⟨w, hw, ho, by rw [← ho, return_P, he]⟩

end StanleyM3.Path
