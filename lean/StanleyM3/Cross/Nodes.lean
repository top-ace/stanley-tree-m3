module
public import StanleyM3.Cross.Center

/-! The first weighted Vandermonde equations. Their degree m−2 range is
enough to isolate a fibre whenever the leading nodes are not distinct. -/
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

def points (k H : ℕ) (x : Fin m → RTree) (b i : Fin m) :=
  gamma k H (x b) - gamma k H (x i)

def jump (k : ℕ) (x y : Fin m → RTree) (i : Fin m) := tag k (y i)-tag k (x i)

theorem weight_pow (hh : WeightAt F n A) (d : ℕ) : WeightAt (F^d) (d*n) (A^d) := by
  induction d with
  | zero => simp; exact ⟨fun _ h => by omega,by simp [layer]⟩
  | succ d ih => rw [pow_succ,pow_succ,Nat.succ_mul];exact ih.mul hh

theorem weight_center (g : Opening a m s c k w H l h u v x y) (i : Fin m)
    {z : RTree} (hz : z ∈ l+h) :
    WeightAt (centered (x i).Q z) k (tag k (x i)-tag k z) := by
  have hk : k < a := by have := g.half;omega
  refine ⟨agree_sub.mpr (g.failure.prefix.qagree g.toPair hk.le (g.left_mem i) hz),?_⟩
  rw [centered,layer_sub,truncate_Q _ _ (hk.trans_eq (g.left_order i).symm),
    truncate_Q _ _ (hk.trans_eq (g.maximal _ hz).symm)]
  rfl

theorem jump_moment (g : Opening a m s c k w H l h u v x y) (b : Fin m) (hj : j+1 < m) :
    ∑ i, jump k x y i * points k H x b i ^ j = 0 := by
  have hm := moments g.toMixed g.paired g.initial_column g.initial_column (fun _ => rfl)
    (g.left_order b) (q:=1) (t:=j) (e:=0) (by omega)
  simp only [pow_one,pow_zero,one_mul,zero_mul,zero_add,add_zero] at hm
  have he := layers_agree hm (show k + j*H < _ by
    have hh := Nat.mul_pos (show 0 < m-(1+j) by omega) g.positive;omega)
  rw [sumDiff,layer_sub,Pairing.layer_sum,Pairing.layer_sum,← sum_sub_distrib] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro i _
  have hx := (weight_center g b (g.left_mem i)).mul
    (weight_pow (g.grad_at b (g.left_mem i)) j)
  have hy := (weight_center g b (g.right_mem i)).mul
    (weight_pow (g.grad_at b (g.right_mem i)) j)
  rw [hx.value,hy.value,g.same_gamma,points,jump]
  ring

theorem moment_poly {K : Type} [CommRing K] {f s : Fin m → K} (P : K[X])
    (hm : ∀ j, j+1 < m → ∑ i, f i*s i^j = 0) (hd : P.natDegree+1 < m) :
    ∑ i, f i * P.eval (s i) = 0 := by
  simp only [eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  simp_rw [show ∀ i, f i * (P.coeff j * s i ^ j) = P.coeff j*(f i*s i ^ j) by intros;ring]
  rw [← mul_sum,hm j (by have := mem_range.mp hj;omega),mul_zero]

def fibre {ι : Type} [Fintype ι] (f : ι → R) (b : R) :=
  (univ : Finset ι).filter (fun i => f i = b)

def classes {ι : Type} [Fintype ι] (f : ι → R) := univ.image f

theorem class_mem {f : Fin m → R} (i : Fin m) : f i ∈ classes f := mem_image_of_mem _ (mem_univ _)

theorem fibre_total {f : Fin m → R} :
    ∑ b ∈ classes f, (fibre f b).card = m := by
  simp only [fibre,card_eq_sum_ones]
  rw [sum_fiberwise_of_maps_to (fun i _ => class_mem i)]
  simp

theorem fibre_moment {f D : Fin m → R} (he : ¬Function.Injective f)
    (hm : ∀ j, j+1 < m → ∑ i, D i*f i^j = 0) (hb : B ∈ classes f) :
    ∑ i ∈ fibre f B, D i = 0 := by
  let S := (classes f).erase B
  let P := Lagrange.nodal S id
  have hc : (classes f).card < m := by
    have h := card_image_le (s:=univ) (f:=f)
    rw [card_univ,Fintype.card_fin] at h
    apply lt_of_le_of_ne h
    intro hh
    apply he
    have hv : Set.InjOn f ↑(univ : Finset (Fin m)) :=
      card_image_iff.mp (by rw [card_univ,Fintype.card_fin];exact hh)
    exact fun i _ => hv (mem_univ i) (mem_univ _)
  have hd : P.natDegree+1 < m := by
    rw [show P = _ from rfl,Lagrange.natDegree_nodal,show S = _ from rfl,card_erase_of_mem hb]
    have := card_pos.mpr (show (classes f).Nonempty from ⟨B,hb⟩)
    omega
  have hp : P.eval B ≠ 0 := by
    rw [show P = _ from rfl,Lagrange.eval_nodal]
    exact prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (mem_erase.mp hi).1.symm
  apply mul_right_cancel₀ hp
  rw [zero_mul,sum_mul,fibre,sum_filter]
  refine Eq.trans (sum_congr rfl ?_) (moment_poly P hm hd)
  intro i _
  by_cases he : f i = B
  · rw [he,ite_eq_left rfl]
  have hi : f i ∈ S := mem_erase.mpr ⟨he,class_mem i⟩
  have hh : P.eval (f i) = 0 := Lagrange.eval_nodal_at_node (v:=id) hi
  rw [ite_eq_right he,hh,mul_zero]

end StanleyM3.Cross
