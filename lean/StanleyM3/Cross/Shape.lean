module
public import StanleyM3.Cross.Change

/-! The two exact axes for the profiles at a first change. -/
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

variable {X₁ X₂ : Fin m → RTree} {D G : Fin m → R}

def minusP (x y : Fin m → RTree) (i : Fin m) : R := (y i).P - (x i).P
def plusP (x y : Fin m → RTree) (i : Fin m) : R := (x i).P + (y i).P

structure Axes (j k H : ℕ) (x y : Fin m → RTree) (D G : Fin m → R) : Prop where
  left : ∀ i, (x i).order=j
  right : ∀ i, (y i).order=j
  varies : ¬∃ w, (∀ i, x i=w) ∧ (∀ i, y i=w)
  gpure : ∀ i, Pure H (G i)
  dpure : ∀ i, Pure k (D i)
  dnonzero : ∀ i, D i ≠ 0
  distinct : Function.Injective G
  diff : ∀ b i, minusP x y i * D b = minusP x y b * D i
  sums : ∀ b i t, (plusP x y b-plusP x y i)*(G b-G t) =
    (plusP x y b-plusP x y t)*(G b-G i)

theorem exact_trunk (hU : layer F 0 = 1) (hA : Pure H A) (hB : Pure H B)
    {C D X Y : R} (hC : (wt C).natDegree < j) (hD : (wt D).natDegree < j)
    (hx : Agree j X (C*F)) (hy : Agree j Y (D*F)) (he : Agree (j+H) (X*A) (Y*B)) :
    C*A=D*B := by
  rw [add_comm j] at he
  have hv := (aff_power hx.symm hA).trans (he.trans (aff_power hy hB))
  rw [mul_right_comm C F,mul_right_comm D F] at hv
  apply (hv.cancel (starts_zero.mpr (hU.trans_ne one_ne_zero))).eq_of_bound
  · rw [map_mul,hA]
    exact natDegree_mul_le.trans_lt ((Nat.add_lt_add_of_lt_of_le hC
      (natDegree_C_mul_X_pow_le ..)).trans_eq (add_comm _ _))
  rw [map_mul,hB]
  exact natDegree_mul_le.trans_lt ((Nat.add_lt_add_of_lt_of_le hD
    (natDegree_C_mul_X_pow_le ..)).trans_eq (add_comm _ _))

theorem minus_degree (h₁ : ∀ i, (x i).order=j) (h₂ : ∀ i, (y i).order=j) (i : Fin m) :
    (wt (minusP x y i)).natDegree < j := by
  rw [minusP,map_sub]
  exact (natDegree_sub_le ..).trans_lt (max_lt ((y _).P_degree.trans_eq (h₂ _))
    ((x _).P_degree.trans_eq (h₁ _)))

theorem plus_degree (h₁ : ∀ i, (x i).order=j) (h₂ : ∀ i, (y i).order=j) (b i : Fin m) :
    (wt (plusP x y b-plusP x y i)).natDegree < j := by
  have hh (t) : (wt (plusP x y t)).natDegree < j := by
    rw [plusP,map_add]
    exact (natDegree_add_le ..).trans_lt (max_lt ((x _).P_degree.trans_eq (h₁ _))
      ((y _).P_degree.trans_eq (h₂ _)))
  rw [map_sub]
  exact (natDegree_sub_le ..).trans_lt (max_lt (hh b) (hh i))

def localUpper (k j : ℕ) (x : Fin m → RTree) := fun i => underneath k j (x i)

variable (g : Alternate a m s c k w H l h u v x y) (f : Frames a k d x y W P)
  (hc : Change l h k j) (hj : j ≤ H)
include g f hc hj

theorem transfer_sum (b i : Fin m) :
    Agree j (both x y (Bcol x b (a-k-j)) i - both x y (Bcol x b (a-k-j)) b)
      ((plusP (localUpper k j x) (localUpper k j y) b -
        plusP (localUpper k j x) (localUpper k j y) i)*product (x b) k) := by
  have hh := (f.transfer_diff g.toOpening hc hj (g.left_mem b) (g.left_mem b) (g.left_mem i)).add
    (f.transfer_diff g.toOpening hc hj (g.left_mem b) (g.right_mem b) (g.right_mem i))
  unfold both Bcol grad plusP localUpper
  convert hh using 1 <;> ring

theorem transfer_diff (b i : Fin m) :
    Agree j (spread x y (Bcol x b (a-k-j)) i)
      (minusP (localUpper k j x) (localUpper k j y) i*product (x b) k) := by
  rw [spread,Bcol,grad,grad,sub_sub_sub_cancel_left]
  exact f.transfer_diff g.toOpening hc hj (g.left_mem b) (g.right_mem i) (g.left_mem i)

theorem two_axes :
    Axes j k H (localUpper k j x) (localUpper k j y)
      (jump k x y) (fun i => gamma k H (x i)) := by
  have h₁ (i) : (localUpper k j x i).order = j := hc.order (g.left_mem i)
  have h₂ (i) : (localUpper k j y i).order = j := hc.order (g.right_mem i)
  have hn := hc.ne (show k+j < a by have := g.triple;have := g.hlt;omega)
  refine ⟨h₁,h₂,?_,fun _ => layer_pure ..,jump_pure k x y,
    fun i => sub_ne_zero.mpr (g.different i),g.gamma_injective,?_,?_⟩
  · rintro ⟨z,hz,hz'⟩
    apply hc.varying
    apply g.cross_common
    intro s hs t ht
    obtain ⟨i,rfl⟩ := g.paired.cover_left hs
    obtain ⟨u,rfl⟩ := g.paired.cover_right ht
    exact (hz i).trans (hz' u).symm
  · intro b i
    have h₀ := g.B_diff b i (g.free_column hj) (fun e => (hn e).elim)
    rw [mul_comm (jump k x y i)] at h₀
    exact exact_trunk (product_zero (x b) k) (jump_pure k x y b) (jump_pure k x y i)
      (minus_degree h₁ h₂ i) (minus_degree h₁ h₂ b)
      (transfer_diff g f hc hj b i) (transfer_diff g f hc hj b b)
      (h₀.mono (show j+k ≤ 0+k+H by omega))
  intro b i t
  exact exact_trunk (product_zero (x b) k) (points_pure k H x b t) (points_pure k H x b i)
    (plus_degree h₁ h₂ b i) (plus_degree h₁ h₂ b t)
    (transfer_sum g f hc hj b i) (transfer_sum g f hc hj b t)
    ((g.B_affine b i t (g.free_column hj) hn).mono (by omega))

end StanleyM3.Cross
