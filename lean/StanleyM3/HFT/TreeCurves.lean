module
public import StanleyM3.HFT.Parameters
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.High
open RTree Polynomial Unused Place
variable {r j n : ℕ} {x y z v w v' : RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {s t' : Multiset RTree} {t : E}

def partA (π : R →+* E) (j : ℕ) (x : RTree) :=
  (A j x).map (coord π (j-1))
def partB (π : R →+* E) (j : ℕ) (x v : RTree) :=
  (v.D + C (theta j x)).map (coord π (j-1))

theorem tree_curve (π : R →+* E) (hs : Short j x) (h : WithChild j x z v)
    (hx : x.order = r) (hb : r < 2*j) :
    curve (partA π j x) (partB π j x v) (π (p j)) (π (translated r j x)) = x.D.map π := by
  have := upper_order h
  have hB : LowPoly j (v.D + C (theta j x)) :=
    LowPoly.add (cut_tree (by omega : v.order ≤ j-1)) (low_theta hs (by omega))
  rw [curve,partA,partB,coord_back π (low_A _ _),coord_back π hB,
    child_form hs h (by omega),hx]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]

theorem tree_shape (π : R →+* E) (h : WithChild j x z v) (hx : x.order = r) :
    Shape (partA π j x) (partB π j x v) j (r-j) := by
  have := upper_order h
  have := v.order_pos
  have := z.order_pos
  have := h.1
  have hl := degree_lt_degree (show (C (theta j x)).natDegree < v.D.natDegree by
    rw [natDegree_C,D_degree]; exact v.order_pos)
  have hm := v.D_monic.add_of_left hl
  refine ⟨by omega,by omega,(monic_A j x).map _,hm.map _,?_,?_⟩
  · rw [partA,(monic_A j x).natDegree_map,deg_A]; omega
  · rw [partB,hm.natDegree_map,natDegree_add_eq_left_of_degree_lt hl,D_degree]; omega

theorem same_upper (hi : Independent π r) (hj : j < r) (hb : r < 2*j)
    (hx : x.order = r) (hy : y.order = r)
    (h : WithChild j x z v) (h' : WithChild j y w v')
    (hd : (partB π j x v - partB π j y v').natDegree = 0) : v = v' := by
  have := upper_order h
  have := upper_order h'
  apply core_inj (by omega)
  apply low_equal hi hj (low_upper (by omega)) (low_upper (by omega))
  have he := congrArg (Polynomial.map (algebraMap (lower π (j-1)) E)) (eq_C_of_natDegree_eq_zero hd)
  rw [Polynomial.map_sub,partB,partB,Polynomial.map_add,Polynomial.map_add,
    Polynomial.map_add,Polynomial.map_add,
    coord_back π (show LowPoly j v.D from cut_tree (by omega : v.order ≤ j-1)),
    coord_back π (show LowPoly j v'.D from cut_tree (by omega : v'.order ≤ j-1))] at he
  ext i
  cases i with
  | zero => rw [coeff_map,coeff_map,core_zero,core_zero,map_zero]
  | succ i =>
    have e := congrArg (fun f : E[X] => f.coeff (i+1)) he
    simp only [D_eq,Polynomial.map_add,Polynomial.map_C,coeff_sub,coeff_add,coeff_C,
      Nat.succ_ne_zero,↓reduceIte,add_zero,sub_eq_zero] at e
    exact e

theorem den_bound {K : Type} [Field K] {P Q : K[X]} (hp : P.Monic) (hq : Q.Monic)
    (he : P.natDegree = n) (hf : Q.natDegree = n) (hn : 0 < n) :
    (P-Q).natDegree < n := by
  have hl := natDegree_sub_le P Q
  rw [he,hf,max_self] at hl
  apply hl.lt_of_ne
  intro hd
  have h₀ : (P-Q).coeff n ≠ 0 := by
    rw [← hd,← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hd.symm ▸ hn))
  apply h₀
  rw [coeff_sub,← he,← leadingCoeff,hp.leadingCoeff,he,← hf,← leadingCoeff,hq.leadingCoeff,sub_self]

omit [CharZero E] in
theorem same_D (hi : Independent π r) (hj : j < r) (hx : x.order = r) (hy : y.order = r)
    (hs : Short j x) (hs' : Short j y) (he : x.D.map π = y.D.map π) : x = y := by
  apply core_inj (hx.trans hy.symm)
  apply low_equal hi hj (low_core hs) (low_core hs')
  ext i
  cases i with
  | zero => rw [coeff_map,coeff_map,core_zero,core_zero,map_zero]
  | succ i =>
    have e := congrArg (fun f : E[X] => f.coeff (i+1)) he
    simp only [D_eq,Polynomial.map_add,Polynomial.map_C,coeff_add,coeff_C,
      Nat.succ_ne_zero,↓reduceIte,add_zero] at e
    exact e

theorem constant_sign (hi : Independent π r) (hj : j < r) (hb : r < 2*j)
    (hx : x.order = r) (hy : y.order = r) (hs : Short j x) (hs' : Short j y)
    (h : WithChild j x z v) (h' : WithChild j y w v')
    (hd : (partB π j x v - partB π j y v').natDegree = 0) :
    (partA π j y - partA π j x).coeff j = -(partB π j x v - partB π j y v').leadingCoeff := by
  obtain rfl := same_upper hi hj hb hx hy h h' hd
  rw [leadingCoeff,hd,coeff_sub,coeff_sub,partA,partA,partB,partB,coeff_map,coeff_map,
    coeff_map,coeff_map,high_coeff hs' (by omega) _ le_rfl,high_coeff hs (by omega) _ le_rfl,
    coeff_add,coeff_add,coeff_C_zero,coeff_C_zero,theta,theta,map_add,map_add]
  ring

end StanleyM3.HFT.High
