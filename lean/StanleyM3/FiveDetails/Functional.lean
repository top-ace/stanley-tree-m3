module
public import StanleyM3.FiveDetails.Extension

/-! The junction formula holds for every row functional. Take weight layers before applying the functional. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}
open Gamma (contraction)
def probe (W U : Fin m → R) (i : ℕ) := ∑ t,W t*layer (U t) i
def pairedLabel (j : ℕ) (x y : Fin m → RTree) (i : Fin m) :=
  layer ((x i).P-(y i).P) j

theorem probe_layers (W U : Fin m → R) (n d : ℕ) :
    layer (probe W U n) d=if n≤d then probe (fun i => layer (W i) (d-n)) U n else 0 := by
  rw [probe,Pairing.layer_sum]
  by_cases hn : n≤d
  · rw [ite_eq_left hn]
    exact sum_congr rfl fun i _ => by rw [Path.layer_product_pure _ (layer_pure ..),ite_eq_left hn]
  rw [ite_eq_right hn]
  exact sum_eq_zero fun i _ => by rw [Path.layer_product_pure _ (layer_pure ..),ite_eq_right hn]

theorem probe_pure (hw : ∀ i,Pure e (V i)) (U : Fin m → R) (n : ℕ) :
    layer (∑ i,U i*V i) n=if e≤n then probe V U (n-e) else 0 := by
  rw [Pairing.layer_sum]
  by_cases hn : e≤n
  · rw [ite_eq_left hn]
    exact sum_congr rfl fun i _ => by
      rw [Path.layer_product_pure _ (hw i),ite_eq_left hn,mul_comm]
  rw [ite_eq_right hn]
  exact sum_eq_zero fun i _ => by rw [Path.layer_product_pure _ (hw i),ite_eq_right hn]

variable (p : Point g x y q w j)
include p

theorem Point.probe_homogeneous (hw : ∀ i,Pure e (V i))
    (hh : ∀ n<j-k,probe V (jump a j x y) n=0) (n : ℕ) :
    probe V (jump a j x y) n=probe V (pairedLabel j x y) n := by
  have hb : contraction x y V (slope (a-j))=-(∑ i,jump a j x y i*V i) := by
    rw [contraction,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [jump,slopeAt,slopeAt];ring
  have hp : contraction x y V (label j)=-(∑ i,pairedLabel j x y i*V i) := by
    rw [contraction,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [pairedLabel,Path.layer_sub,label,label];ring
  have he : Agree (j-k+e) (contraction x y V (slope (a-j))) 0 := by
    rw [hb]
    apply Agree.vanish_neg
    apply agree_zero.mpr
    intro i hi
    rw [probe_pure hw]
    split
    · exact hh (i-e) (by omega)
    rfl
  have ht := p.junction hw he
  rw [hb,hp,neg_inj] at ht
  have hv := congrArg (fun F => layer F (n+e)) ht
  rwa [probe_pure hw,probe_pure hw,ite_eq_left (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel] at hv

theorem Point.probe_integral (hh : ∀ n<j-k,probe V (jump a j x y) n=0) (n : ℕ) :
    probe V (jump a j x y) n=probe V (pairedLabel j x y) n := by
  suffices wt (probe V (jump a j x y) n)=wt (probe V (pairedLabel j x y) n) by
    exact (wt_one _).symm.trans ((congrArg (eval 1) this).trans (wt_one _))
  ext i : 2
  change layer _ i=layer _ i
  rw [probe_layers,probe_layers]
  split
  · apply p.probe_homogeneous (fun _ => layer_pure ..)
    intro d hd
    have ht := probe_layers V (jump a j x y) d (i-n+d)
    rw [hh d hd,layer,map_zero,coeff_zero,ite_eq_left (by omega),Nat.add_sub_cancel] at ht
    exact ht.symm
  rfl

end StanleyM3.FiveDetails
