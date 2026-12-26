module
public import StanleyM3.Cross.CombineMoments

@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path Finset
open scoped Classical
variable {a m s c k w H J n d e δ σ α β b j r q K : ℕ} {l h u v : Multiset RTree}
open Pairing (initial initial_layer Fr emb emb_ne emb_injective)
variable {x y W : Fin m → RTree} {b₀ i₀ t₀ : Fin m} {z : RTree}
variable {F G : R}

def etaSeries (a k H : ℕ) (z : RTree) : Fr[X] := (secondary (a-k) H z).map emb

def etaHead (a k H : ℕ) (z : RTree) : Fr := (etaSeries a k H z).coeff 0

theorem etaCoeff (a k H j : ℕ) (x : Fin m → RTree) (b i : Fin m) :
    (etaSeries a k H (x b)-etaSeries a k H (x i)).coeff j =
      emb (layer (nodeAt a k x b i) (j+H)) := by
  rw [etaSeries,etaSeries,coeff_sub,coeff_map,coeff_map,
    secondary_coeff,secondary_coeff,nodeAt,grad,layer_sub,map_sub]

variable (z₀ : Alternate a m s c k w H l h u v x y)
include z₀

theorem Alternate.etaHead_sub (b i : Fin m) :
    etaHead a k H (x b)-etaHead a k H (x i)=emb (points k H x b i) := by
  rw [etaHead,etaHead,← coeff_sub,etaCoeff,zero_add,(z₀.nodes_at b i).value]

theorem Alternate.head_injective : Function.Injective (fun i => etaHead a k H (x i)) := by
  intro i j he
  by_contra hn
  exact emb_ne (z₀.point_ne hn) ((z₀.etaHead_sub i j).symm.trans (sub_eq_zero.mpr he))

theorem Alternate.eta_pair (hk : 2*H ≤ k) (i : Fin m) :
    X^H ∣ etaSeries a k H (y i)-etaSeries a k H (x i) := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [etaSeries,etaSeries,coeff_sub,coeff_map,coeff_map,secondary_coeff,secondary_coeff,
    ← map_sub,← layer_sub,z₀.pair_slope]
  change emb (layer (jump k x y i) (j+H))=0
  rw [layer_pure_zero (jump_pure k x y i) (by omega),map_zero]

theorem Alternate.eta_ratio (hk : 2*H ≤ k) (b i t : Fin m) (hj : j < H) :
    ((etaSeries a k H (x b)-etaSeries a k H (x i)).coeff j) *
        (etaHead a k H (x b)-etaHead a k H (x t)) =
      ((etaSeries a k H (x b)-etaSeries a k H (x t)).coeff j) *
        (etaHead a k H (x b)-etaHead a k H (x i)) := by
  rw [etaCoeff,etaCoeff,z₀.etaHead_sub,z₀.etaHead_sub,← map_mul,← map_mul,
    z₀.node_layer b i t (by omega)]

theorem Alternate.eta_affine (hk : 2*H ≤ k) :
    ∃ A B : Fr[X], B.coeff 0=1 ∧ ∀ i,
      X^H ∣ etaSeries a k H (x i)-(A+B*C (etaHead a k H (x i))) := by
  let b : Fin m := ⟨0,by have := z₀.three;omega⟩
  let t : Fin m := ⟨1,by have := z₀.three;omega⟩
  let L := fun i => etaSeries a k H (x i)
  let M := fun i => etaHead a k H (x i)
  have hn : M b-M t≠0 := sub_ne_zero.mpr (z₀.head_injective.ne (show b≠t by simp [b,t]))
  let B := (L b-L t)*C (M b-M t)⁻¹
  refine ⟨L b-B*C (M b),B,?_,fun i => ?_⟩
  · unfold B
    rw [coeff_mul_C,coeff_sub]
    exact mul_inv_cancel₀ hn
  apply X_pow_dvd_iff.mpr
  intro j hj
  have he := z₀.eta_ratio hk b i t hj
  change (L b-L i).coeff j*(M b-M t)=(L b-L t).coeff j*(M b-M i) at he
  change (L i-(L b-B*C (M b)+B*C (M i))).coeff j=0
  simp only [B,coeff_sub,coeff_add,coeff_mul_C] at he ⊢
  apply mul_right_cancel₀ hn
  rw [zero_mul]
  linear_combination -he + ((L b).coeff j-(L t).coeff j)*(M b-M i)*inv_mul_cancel₀ hn


/-- The common affine series has linear multiplier with constant term
one. Both signs use the head of the same paired row. -/
theorem Alternate.betaleading {P : List RTree} (f : Frames a k d x y W P) :
    Function.Injective (fun i => etaHead a k H (x i)) ∧ 2*H < d ∧
    ∃ A B : Fr[X], B.coeff 0=1 ∧ ∀ i,
      X^H ∣ etaSeries a k H (x i)-(A+B*C (etaHead a k H (x i))) ∧
      X^H ∣ etaSeries a k H (y i)-(A+B*C (etaHead a k H (x i))) := by
  have hd := f.double_height z₀
  have hk : 2*H ≤ k := by have := f.length;omega
  obtain ⟨A,B,hB,hA⟩ := z₀.eta_affine hk
  refine ⟨z₀.head_injective,hd,A,B,hB,fun i => ⟨hA i,?_⟩⟩
  simpa only [sub_add_sub_cancel] using dvd_add (z₀.eta_pair hk i) (hA i)

end StanleyM3.Cross
