module
public import StanleyM3.Gamma.RowTests

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path
variable {μ : ℕ} {t : Fin m} {W : Fin m → R}

theorem cut_degree (hm : 3 ≤ m) (hi : 0 < i) :
    (m-1-i)*k+k ≤ (m-1)*k := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem shift_strip (ha : Pure e A) (hn : A ≠ 0)
    (h : Agree n (A*F) 0) : Agree (n-e) F 0 := by
  apply agree_zero.mpr
  intro i hi
  have hh := layers_agree h (show i+e<n by omega)
  rw [mul_comm,layer_product_pure _ ha,ite_eq_left (by omega),Nat.add_sub_cancel] at hh
  exact (mul_eq_zero.mp hh).resolve_right hn

theorem Gate.omitted (H : Gate g x y q w b j) (hi : 0 < i) :
    contraction x y (weights k x i) (label j) = 0 := by
  have hx := project_value H.toMatching g.basic.price_le H.base_cost g.theta
    (g.basic.constant (Pairing.low_degree (by simp))) i
  have hq : j+(m-1-i)*k < w := by
    have := cut_degree (k:=k) g.three hi
    have := H.order
    have := H.early
    have := g.positive
    omega
  have hy := layers_agree hx hq
  rw [contraction,layer_sum] at hy
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hy
  rw [layer_product_pure _ (weight_purity ..),ite_eq_left (by omega),Nat.add_sub_cancel,
    Path.layer_sub,Path.truncate_Q _ _ (by rw [g.right _ (H.memR _)];have := H.half;omega),
    Path.truncate_Q _ _ (by rw [g.left _ (H.memL _)];have := H.half;omega)]
  rfl

theorem Gate.extras (H : Gate g x y q w b j) (hp : ∀ i, Pure n (W i))
    (he : Agree (j-b+n) (contraction x y W (fun z => extra z j)) 0) :
    contraction x y W (fun z => extra z j)=0 := by
  by_cases hv : Present g.base j
  · choose U hu eU using fun t => H.above_base hv (H.inL t)
    choose V hv' eV using fun t => H.above_base hv (H.inR t)
    let p := route g.base b
    have eq : contraction x y W (fun z => extra z j) =
        weightedQ (plug p ∘ V) W-weightedQ (plug p ∘ U) W := by
      rw [contraction,weightedQ,weightedQ,← sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [Function.comp_def,extra]
      rw [ite_eq_left ((H.present_all (H.inL i)).mpr hv),
        ite_eq_left ((H.present_all (H.inR i)).mpr hv),eU,eV,sub_mul]
    rw [eq,agree_sub] at he
    rw [eq,sub_eq_zero]
    exact rejoin hp hv' hu (by have := H.later;omega) p he
  have hz (z) (h : z ∈ l+h) : extra z j=0 := by rw [extra,ite_eq_right (mt (H.present_all h).mp hv)]
  exact sum_eq_zero fun i _ => by dsimp only; rw [hz _ (H.inL i),hz _ (H.inR i),sub_self,zero_mul]

namespace Mismatch
variable (H : Mismatch g x y q w b j μ e t)
include H

theorem junction (hi : 0 < i) : contraction x y (weights k x i) (slope (a-j))=0 := by
  have he : contraction x y (weights k x i) (slope (a-j)) =
      contraction x y (weights k x i) (fun z => extra z j) := by
    rw [← zero_add (contraction x y (weights k x i) (fun z => extra z j)),← H.omitted hi,contraction,contraction,contraction,
      ← sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [H.pair_diff,add_mul]
  have hd : contraction x y (weights k x i) (StanleyM3.Gamma.paidMark a j e) =
      shift e * contraction x y (weights k x i) (slope (a-j)) := by
    simp only [contraction,StanleyM3.Gamma.paidMark,mul_sum,mul_sub,sub_mul,mul_assoc]
  have hl := H.lower i
  rw [hd,he] at hl
  rw [he]
  apply H.extras (weight_purity k x i)
  refine (shift_strip (shift_pure e) (shift_ne e) hl).mono ?_
  have := cut_degree (k:=k) g.three hi
  have := H.last_layer
  have := H.charge
  have := H.order
  omega

end Mismatch

end StanleyM3.Gamma
