module
public import StanleyM3.Cross.PathMark

/-! The omitted-root profiles immediately below the cut agree below H.
At H their differences are the negatives of the trunk differences. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

def underneath (k j : ℕ) (z : RTree) := upper (lower z k) j

def Known (l h : Multiset RTree) (k j : ℕ) : Prop :=
  ∀ z ∈ l+h, ∀ z' ∈ l+h, SameThrough (lower z k) (lower z' k) j

variable (g : Opening a m s c k w H l h u v x y) (f : Frames a k d x y W P)
include g

theorem Opening.triple : 3*k < a := (Nat.mul_le_mul_right _ g.three).trans_lt g.narrow

theorem Opening.deep (hj : j ≤ H) : k < a-k-j ∧ 2*j < a-k := by
  have := g.triple
  have := g.hlt
  omega

theorem Opening.pair_trunk (i : Fin m) : product (x i) k = product (y i) k := by
  have hh : SameThrough (x i) (y i) k := by
    apply (sameThrough_iff ((g.left_order i).trans (g.right_order i).symm)).mpr
    intro j hj hp
    rcases hj.eq_or_lt with e|e
    · subst j
      exact code_eq_iff.mpr ⟨iff_of_true (g.present (g.left_mem i)) (g.present (g.right_mem i)),
        fun _ => (g.paired.same i).symm⟩
    exact g.failure.before.upper _ (by omega) hp _ (g.left_mem i) _ (g.right_mem i)
  exact hh.product_eq le_rfl (g.half.le.trans_eq (g.left_order i).symm)

theorem Opening.lower_total (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree k (product z k*(lower z k).P) (product z' k*(lower z' k).P) := by
  have he (u) (hu : u ∈ l+h) : Agree k u.P (product u k*(lower u k).P) :=
    (remove_path (g.present hu)).mono (by rw [g.maximal u hu];have := g.half;omega)
  exact (he _ hz).symm.trans ((show Agree k z.P z'.P from
    fun i hi => g.failure.prefix _ hi _ hz _ hz').trans (he _ hz'))

include f

theorem Frames.lower_common (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree H (lower z k).P (lower z' k).P := by
  have ht := (g.lower_total hz hz').mono g.hlt.le
  have hv := ht.trans ((f.trunks g hz' hz).mul (Agree.refl _ _))
  rw [mul_comm (product z k),mul_comm (product z k)] at hv
  exact hv.cancel (off_start _)

theorem Frames.lower_head (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    layer (lower z k).P H - layer (lower z' k).P H =
      gamma k H z' - gamma k H z := by
  have hv := agree_sub.mpr (g.lower_total hz hz')
  have ht := layers_agree hv g.hlt
  rw [show product z k*(lower z k).P-product z' k*(lower z' k).P =
      product z k*((lower z k).P-(lower z' k).P) +
      (lower z' k).P*(product z k-product z' k) by ring,
    Connected.layer_add,product_at _ (agree_sub.mpr (f.lower_common g hz hz')),
    product_at _ (agree_sub.mpr (f.trunks g hz hz')),product_zero,P_zero,one_mul,one_mul,
    layer_sub,← ((f.first g hz).sub (f.first g hz')) H (f.height g),
    g.slope_layer hz' hz g.hlt] at ht
  linear_combination ht

omit f in
theorem Opening.lower_pair (i : Fin m) :
    Agree k (lower (x i) k).P (lower (y i) k).P := by
  have hv := g.lower_total (g.left_mem i) (g.right_mem i)
  rw [g.pair_trunk i,mul_comm (product (y i) k),mul_comm (product (y i) k)] at hv
  exact hv.cancel (off_start _)

theorem Frames.low_piece (hz : z ∈ l+h) (hz' : z' ∈ l+h)
    (hj : j ≤ H) (hp : 0 < j) (hc : Known l h k (j-1))
    (hr : Present (lower z k) j) (hr' : Present (lower z' k) j) :
    Agree j (E (lower z k) j-E (lower z' k) j)
      ((underneath k j z).P-(underneath k j z').P) := by
  rw [(hc z hz z' hz').first_eq hp (by rw [g.low_order hz];exact (g.deep hj).2)
    ((f.lower_common g hz hz').mono hj),extra,extra,ite_eq_left hr,ite_eq_left hr']
  have he : Agree j (layer (lower z k).P j-layer (lower z' k).P j) 0 := agree_sub.mpr
    (fun i hi => (upper_low _ hi).trans (upper_low _ hi).symm)
  simpa only [zero_add,underneath] using he.add
    (((truncate_Q _).mono (hr.upper_order hp).ge).sub
      ((truncate_Q _).mono (hr'.upper_order hp).ge))

end StanleyM3.Cross
