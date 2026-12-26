module
public import StanleyM3.Cross.Geom

/-! Pure slope moments force a common slope ratio through the smaller
of k and twice the first contact. The divided-power matrix has the
Vandermonde matrix as its leading form. -/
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

open Pairing (WeightAt)

def nodeAt (a k : ℕ) (x : Fin m → RTree) (b i : Fin m) := grad (x b) (a-k) (x i)

theorem points_zero (k H : ℕ) (x : Fin m → RTree) (b : Fin m) :
    points k H x b b = 0 := sub_self _

theorem node_zero (a k : ℕ) (x : Fin m → RTree) (b : Fin m) : nodeAt a k x b b = 0 :=
  sub_self _

theorem points_pure (k H : ℕ) (x : Fin m → RTree) (b i : Fin m) :
    Pure H (points k H x b i) := by rw [points,gamma,gamma,← layer_sub];exact layer_pure _ _

theorem jump_pure (k : ℕ) (x y : Fin m → RTree) (i : Fin m) : Pure k (jump k x y i) := by
  rw [jump,tag,tag,← layer_sub];exact layer_pure _ _

variable (z : Alternate a m s c k w H l h u v x y)
include z

theorem Alternate.point_ne (hbi : b ≠ i) : points k H x b i ≠ 0 :=
  sub_ne_zero.mpr (z.gamma_injective.ne hbi)

theorem Alternate.jump_start (i : Fin m) : Starts k (jump k x y i) :=
  ⟨(Pairing.weight_pure (jump_pure k x y i)).low,
    (layer_self (jump_pure k x y i)).trans_ne (sub_ne_zero.mpr (z.different i))⟩

theorem Alternate.nodes_at (b i : Fin m) :
    WeightAt (nodeAt a k x b i) H (points k H x b i) := z.grad_at b (z.left_mem i)

theorem Alternate.node_pair (b i : Fin m) :
    nodeAt a k x b i - grad (x b) (a-k) (y i) = jump k x y i := by
  rw [nodeAt,grad,grad,sub_sub_sub_cancel_left,z.pair_slope];rfl

theorem Alternate.linear_power (b : Fin m) (hj : j+2 ≤ m) :
    Agree (k+j*H+min H (k-H)) (∑ i,jump k x y i*(nodeAt a k x b i)^j) 0 := by
  have hv := moments z.toMixed z.paired z.initial_column z.initial_column
    (fun _ => rfl) (z.left_order b) (q:=0) (e:=0) (t:=j+1) (by omega)
  simp only [zero_add,add_zero,zero_mul,pow_zero,one_mul,sumDiff,← sum_sub_distrib] at hv
  have h₁ := Nat.le_mul_of_pos_left k (show 0 < m-(j+1) by omega)
  have hk := z.hlt
  have hp (i : Fin m) :
      Agree (k+j*H+(k-H))
        (grad (x b) (a-k) (x i) ^ (j+1)-grad (x b) (a-k) (y i) ^ (j+1))
        ((j+1:ℕ) • (jump k x y i * nodeAt a k x b i ^ j)) := by
    have hm : Agree (H+(k-H)) (nodeAt a k x b i) (grad (x b) (a-k) (y i)) := by
      rw [← agree_sub,z.node_pair,Nat.add_sub_cancel' hk.le];exact (z.jump_start i).1
    have h₀ := pair_power hm (z.nodes_at b i).low j
    rw [Nat.add_sub_cancel' hk.le,← add_assoc,z.node_pair] at h₀
    exact h₀
  rw [Nat.succ_mul] at hv
  have he := agree_sum (s:=univ) (fun i _ => hp i)
  rw [← smul_sum] at he
  apply Agree.cancel_smul (Nat.succ_ne_zero j)
  rw [smul_zero]
  exact (he.symm.mono (by omega)).trans (hv.mono (by omega))

theorem Alternate.node_ratio (b i t : Fin m) :
    Agree (H+min k (2*H)) (nodeAt a k x b i * points k H x b t)
      (nodeAt a k x b t * points k H x b i) := by
  by_cases hb : b=t
  · subst t
    rw [points_zero,node_zero,mul_zero,zero_mul]
    exact Agree.refl _ _
  let F := nodeAt a k x b
  let G := points k H x b
  let U (j : Fin m) := F j * G t
  let V (j : Fin m) := F t * G j
  let W (j : Fin m) := (U j - V j) * jump k x y j
  let S := (univ.erase b).erase t
  let M (n : ℕ) (j : Fin m) := between (U j) (V j) n
  let C' (n : ℕ) : R := ((n+1:ℕ):R)*G t^n
  have hm := z.three
  have hk := z.hlt
  have hM (r : ℕ) (j : Fin m) : WeightAt (M r j) (r*(H+H)) (C' r*G j^r) := by
    have hu := (z.nodes_at b j).mul (Pairing.weight_pure (points_pure k H x b t))
    have hv := (z.nodes_at b t).mul (Pairing.weight_pure (points_pure k H x b j))
    rw [mul_comm (points k H x b j)] at hu
    have he := between_at hu hv r
    rw [mul_pow,← mul_assoc] at he
    exact he
  have hz (j : Fin m) (hj : j ∉ S) : W j = 0 := by
    simp [S] at hj
    have hd : j=t ∨ j=b := by tauto
    rcases hd with rfl|rfl <;> simp [W,U,V,F,G,node_zero,points_zero]
  have hc (r : ℕ) : C' r ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (pow_ne_zero _ (z.point_ne hb))
  have hd (r : ℕ) (hr : r < m-2) :
      Agree (H+min k (2*H)+k+r*(H+H)) (∑ i,W i*M r i) 0 := by
    have hrd := z.linear_power b (j:=r+1) (by omega)
    have he := jump_moment z.toOpening b (j:=r+1) (by omega)
    have heq : (∑ i,W i*M r i) =
        (∑ i,jump k x y i*F i^(r+1))*G t^(r+1) -
        (∑ i,jump k x y i*G i^(r+1))*F t^(r+1) := by
      rw [sum_mul,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [show W i*M r i = ((U i - V i) * between (U i) (V i) r)*jump k x y i by
        unfold W M;ring,between_eq]
      unfold U V
      rw [mul_pow,mul_pow]
      ring
    rw [heq,show ∑ i,jump k x y i*G i^(r+1) = 0 from he,zero_mul,sub_zero]
    have hpow := (Pairing.weight_pure (points_pure k H x b t)).low.pow_zero (r+1)
    exact (hrd.vanish_mul hpow).mono (by simp only [Nat.left_distrib,Nat.succ_mul];omega)
  have hh : Agree (H+min k (2*H)+k) (W i) 0 :=
    weighted_few (z.points_injective b) (S:=S) (L:=m-2) (two_zeros hb (by omega)).le hz
      (fun r _ => hc r) (fun r _ => hM r) hd i
  exact agree_sub.mp (cancel_weight (z.jump_start i) hh)

theorem Alternate.node_layer (b i t : Fin m) (hj : j < min k (2*H)) :
    layer (nodeAt a k x b i) j * points k H x b t =
      layer (nodeAt a k x b t) j * points k H x b i := by
  have he := z.node_ratio b i t (j+H) (by omega)
  rwa [split_pure (points_pure k H x b t),split_pure (points_pure k H x b i),
    ite_eq_left (Nat.le_add_left _ _),ite_eq_left (Nat.le_add_left _ _),
    Nat.add_sub_cancel] at he

end StanleyM3.Cross
