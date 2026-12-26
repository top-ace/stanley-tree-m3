module
public import StanleyM3.Connected.JetWindow

/-! The row through a maximal branch x. All quantities are taken on the
actual multiset of opposite branches, including multiplicities. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
open MvPolynomial (pderiv)
variable {a m s r e d : ℕ} {l h u v : Multiset RTree} {x y : RTree}

def crossVal (x y : RTree) : R := tailQ y-tailQ x
def crossIndex (x y : RTree) := (xi (y.P-x.P)).natTrailingDegree
def crossFirst (x y : RTree) := (xi (y.P-x.P)).coeff (crossIndex x y)
def crossDegree (x y : RTree) := (crossFirst x y).natDegree
def rowOrder (x : RTree) (h : Multiset RTree) := (h.map (crossIndex x)).sum
def rowDegree (x : RTree) (h : Multiset RTree) := (h.map (crossDegree x)).sum
def rowProduct (x : RTree) (h : Multiset RTree) := (h.map (crossFirst x)).prod
def crossProduct (x : RTree) (h : Multiset RTree) := (h.map (crossVal x)).prod

theorem xi_U_eq (h : x.order = y.order) : xi x.U = xi y.U := by
  ext i j
  rw [coeff_xi,coeff_xi,layer,layer,U_pure,U_pure,coeff_C_mul_X_pow,coeff_C_mul_X_pow,h]
  split
  · rw [HFT.High.same_bar_U h]
  · rfl

theorem xi_cross (h : x.order = y.order) :
    xi (crossVal x y) = xi (y.P-x.P) := by
  rw [crossVal,tailQ,tailQ,h,sub_sub_sub_cancel_right,Q_eq,Q_eq,map_sub,map_add,
    map_add,xi_U_eq h,add_sub_add_right_eq_sub,map_sub]

theorem xi_tail_zero (x : RTree) : (xi (tailQ x)).coeff 0 = 1 := by
  rw [xi_zero,tailQ,map_sub,Centroid.constant_Q,p,MvPolynomial.constantCoeff_X,sub_zero,map_one]

theorem xi_root_zero (x : RTree) : (xi (-tailQ x)).coeff 0 = -1 := by
  rw [map_neg,coeff_neg,xi_tail_zero]

theorem xi_forest_zero (s : Multiset RTree) : (xi (forest s)).coeff 0 = 1 := by
  have h : MvPolynomial.constantCoeff (forest s) = 1 := by
    simpa only [P_node] using Centroid.constant_P (node s)
  rw [xi_zero,h,map_one]

theorem cross_first (q : Pair a m s l h u v) (hx : x ∈ l) (hy : y ∈ h) :
    XiLead (y.P-x.P) (crossIndex x y) (crossDegree x y) := by
  refine ⟨X_pow_dvd_iff.mpr (fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi),?_,rfl⟩
  exact trailingCoeff_ne_zero.mpr
    (xi_P_ne (q.left x hx) (q.right y hy) (q.separate hx hy).symm)

theorem cross_at (q : Pair a m s l h u v) (hx : x ∈ l) (hy : y ∈ h) :
    At (xi (crossVal x y)) (crossIndex x y) (crossFirst x y) := by
  rw [xi_cross ((q.left x hx).trans (q.right y hy).symm)]
  exact ⟨(cross_first q hx hy).low,rfl⟩

theorem cross_positive (q : Pair a m s l h u v) (hx : x ∈ l) (hy : y ∈ h) :
    0 < crossIndex x y := by
  by_contra! hle
  have hh := cross_at q hx hy
  have hn : crossFirst x y ≠ 0 := (cross_first q hx hy).hit
  apply hn
  rw [← hh.value,Nat.eq_zero_of_le_zero hle,crossVal,map_sub,coeff_sub,
    xi_tail_zero,xi_tail_zero,sub_self]

theorem cross_size (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hx : x ∈ l) (hy : y ∈ h) :
    a-r < crossDegree x y ∧ crossDegree x y < a :=
  (cross_first q hx hy).bounds (q.left x hx) (q.right y hy) (hp.layers.cross hx hy).symm

theorem cross_dvd (hp : Prepared a r l h u v) (hx : x ∈ l) (hy : y ∈ h) :
    X^(a-r) ∣ crossFirst x y :=
  xi_divisible (agree_zero.mp (agree_sub.mpr (hp.layers.cross hx hy).symm)) _

theorem tail_degree (x : RTree) : (wt (tailQ x)).natDegree ≤ x.order := by
  rw [tailQ,map_sub,wt_p]
  exact (natDegree_sub_le _ _).trans (max_le (bounds x).1 (natDegree_C_mul_X_pow_le _ _))

theorem pd_vanish {F : R} {q : ℕ} (hd : (wt F).natDegree < q*r) : pd r q F = 0 := by
  have he : wt (pd r q F) = 0 := by
    ext i
    have h := pd_layer F r q (i+q*r)
    rw [ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,layer,
      coeff_eq_zero_of_natDegree_lt (by omega),pd_zero_poly,layer] at h
    rw [← h,coeff_zero]
  rw [← wt_one (pd r q F),he,eval_zero]

theorem J_two_tail (hx : x.order = a) (hr : a < 2*r) :
    J r e 2 (tailQ x) = 0 := by
  rw [J_def,pd_vanish ((tail_degree x).trans_lt (hx.trans_lt hr)),map_zero,mul_zero]

theorem J_two_cross (hx : x.order = a) (hy : y.order = a) (hr : a < 2*r) :
    J r e 2 (crossVal x y) = 0 := by
  rw [crossVal,map_sub,J_two_tail hx hr,J_two_tail hy hr,sub_zero]

theorem J_one_degree {F : R} (hd : (wt F).natDegree ≤ a) (k : ℕ) :
    ((J r e 1 F).coeff k).natDegree ≤ a-r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact J_degree hd i (by omega)

theorem J_one_cross_degree (hx : x.order = a) (hy : y.order = a) (k : ℕ) :
    ((J r e 1 (crossVal x y)).coeff k).natDegree ≤ a-r := by
  apply J_one_degree
  rw [crossVal,map_sub]
  exact (natDegree_sub_le _ _).trans (max_le ((tail_degree y).trans_eq hy)
    ((tail_degree x).trans_eq hx))

end StanleyM3.Connected

