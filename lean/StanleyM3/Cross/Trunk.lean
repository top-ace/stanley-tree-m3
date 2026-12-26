module
public import StanleyM3.Cross.Reattach

/-! Agreement below a record and the contacts of any common extension. -/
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
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)
variable (p₀ : Reach a m s c k w H J d e δ l h u v x y W P)

include q

theorem Record.pair_product (i : Fin m) : product (x i) J=product (y i) J := by
  rw [q.left_trunk,q.right_trunk]

theorem Record.all_products (hz : z ∈ l+h) : ∃ i,product z J=product (x i) J := by
  rcases Multiset.mem_add.mp hz with hx|hy
  · obtain ⟨i,rfl⟩ := q.paired.cover_left hx
    exact ⟨i,rfl⟩
  obtain ⟨i,rfl⟩ := q.paired.cover_right hy
  exact ⟨i,(q.pair_product i).symm⟩

theorem Record.trunks (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree e (product z J) (product z' J) := by
  obtain ⟨i,hi⟩ := q.all_products hz
  obtain ⟨t,ht⟩ := q.all_products hz'
  rw [hi,ht]
  by_cases he : i=t
  · rw [he];exact Agree.refl _ _
  exact (agree_sub.mp (q.trunk_start he).1).mono (q.drop_bounds he).1

theorem Record.below_total (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree k (product z J*(lower z J).P) (product z' J*(lower z' J).P) := by
  have he (u) (hu : u ∈ l+h) : Agree k u.P (product u J*(lower u J).P) :=
    (remove_path (q.present_J _ hu)).mono
      (by rw [q.maximal _ hu];have := q.half_J;have := q.endpoint;omega)
  exact (he _ hz).symm.trans ((show Agree k z.P z'.P from
    fun i hi => q.failure.prefix _ hi _ hz _ hz').trans (he _ hz'))

theorem Record.below_agree (hz : z ∈ l+h) (hz' : z' ∈ l+h) (hn : n ≤ k)
    (he : Agree n (product z J) (product z' J)) :
    Agree n (lower z J).P (lower z' J).P := by
  have ht := (q.below_total hz hz').mono hn
  have hv := ht.trans (he.symm.mul (Agree.refl _ _))
  rw [mul_comm (product z J),mul_comm (product z J)] at hv
  exact hv.cancel (off_start _)

theorem Record.below_common (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree e (lower z J).P (lower z' J).P :=
  q.below_agree hz hz' (q.height.le.trans q.width) (q.trunks hz hz')

theorem Record.below_head (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    layer (lower z J).P e - layer (lower z' J).P e =
      layer (product z' J) e - layer (product z J) e := by
  have hv := agree_sub.mpr (q.below_total hz hz')
  have ht := layers_agree hv (q.height.trans_le q.width)
  rw [show product z J*(lower z J).P-product z' J*(lower z' J).P =
      product z J*((lower z J).P-(lower z' J).P) +
      (lower z' J).P*(product z J-product z' J) by ring,
    Connected.layer_add,product_at _ (agree_sub.mpr (q.below_common hz hz')),
    product_at _ (agree_sub.mpr (q.trunks hz hz')),product_zero,P_zero,one_mul,one_mul,
    layer_sub,layer_sub] at ht
  linear_combination ht

omit q
include p₀

theorem Reach.follows (hi : i ≠ t)
    (hs : SameThrough (lower (x i) J) (lower (x t) J) δ) :
    Agree (heights k x i t-(H-e)) (slope (a-J-δ) (x i)) (slope (a-J-δ) (x t)) := by
  have hv := agree_sub.mp (p₀.trunk_start hi).1
  have h₀ := p₀.contact_lt_d hi
  have h₁ := p₀.below_agree (p₀.left_mem i) (p₀.left_mem t) (h₀.le.trans p₀.width) hv
  have h₂ := slope_agree hs (p₀.lower_half.trans_eq (p₀.left_below i).symm) h₁
  have h₃ (i) := (p₀.transfer (p₀.left_mem i) p₀.beyond).mono
    (show heights k x _ _-(H-e) ≤ d+δ from h₀.le.trans (Nat.le_add_right _ _))
  exact (h₃ i).trans ((hv.mul h₂).trans (h₃ t).symm)

theorem Reach.control (h : Known l h J δ) : Controlled a k (a-J-δ) (H-e) x y := by
  refine ⟨p₀.endpoint.trans_lt p₀.beyond,by omega,?_,?_⟩
  · exact fun i => p₀.matched_prec i (h _ (p₀.left_mem i) _ (p₀.right_mem i))
  exact fun i t hi => p₀.follows hi (h _ (p₀.left_mem i) _ (p₀.left_mem t))

end StanleyM3.Cross
