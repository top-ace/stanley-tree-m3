module
public import StanleyM3.FiveDetails.Columns

/-! Differentiating the product first, and then paying for all variables except the two free marks. -/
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


def coord (a k : ℕ) (x : Fin m → RTree) (b : Fin m) :=
  transport a k (offset a k x b)
def markedRows (a k j : ℕ) (x y : Fin m → RTree) (b z : Fin m) (L : Fin m → RTree) :=
  ∑ i,row a k j x y b z L i * ∏ t ∈ univ.erase i,coord a k x b (L t).Q
def direction (a k j : ℕ) (x y : Fin m → RTree) (b z : Fin m) :=
  markedRows a k j x y b z x-markedRows a k j x y b z y

def fixedZ (a k : ℕ) (x : Fin m → RTree) (b : Fin m) (F : R) :=
  pderiv (a-k) F - offset a k x b * pderiv a F

variable (p : Point g x y q w j)
include p

theorem Motion.coord_move (d₀ : Motion a k l h M) (b : Fin m) {t : RTree} (ht : t ∈ l+h) :
    coord a k x b (M t.Q)=liftF (M t.Q) :=
  transport_constant (d₀.constant p ht).1 (d₀.constant p ht).2 _

theorem Point.scaled_direction (hbz : b≠z) : scale k x b z * direction a k j x y b z =
    coord a k x b (adj a k j x y b z (core l h)) := by
  have hd := p.adjust b z
  rw [direction,mul_sub,markedRows,markedRows,mul_sum,mul_sum,core,map_sub,
    hd.of_forest p.left,hd.of_forest p.right,map_sub,map_sum,map_sum]
  apply congrArg₂ (·-·)
  · exact sum_congr rfl fun i _ => by
      rw [← mul_assoc,p.scaled_left hbz,move,map_mul,map_prod,hd.coord_move p b (p.inL i)]
  exact sum_congr rfl fun i _ => by
    rw [← mul_assoc,p.scaled_right hbz,move,map_mul,map_prod,hd.coord_move p b (p.inR i)]

theorem Point.z_product (b : Fin m) (L : Fin m → RTree) (l₀ : Multiset RTree)
    (hL : univ.val.map L=l₀) (ha : ∀ i,L i ∈ l+h) (ht : ∀ i,label k (L i)=label k (x i)) :
    coord a k x b (fixedZ a k x b (forest l₀)) =
      X^k * ∑ i,hat (nodes k x i)*∏ t ∈ univ.erase i,coord a k x b (L t).Q := by
  have hm := (p.zder.sub ((Motion.top_free _ k _ _ g.maximal).mul (p.offset_fixed b).1
    (p.offset_fixed b).2))
  let M := Pairing.part (a-k)-offset a k x b • Pairing.part a
  change coord a k x b (M (forest l₀))=_
  rw [hm.of_forest hL,map_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_prod,hm.coord_move p b (ha i)]
  have he : M (L i).Q=nodes k x i := by
    change slope (a-k) (L i)-offset a k x b*pderiv a (L i).Q=_
    rw [top_deriv (g.maximal _ (ha i)),mul_one,p.offset_value b (ha i),ht,add_sub_cancel_left]
    rfl
  rw [he,lift_homogeneous (show Pure k (nodes k x i) from layer_pure ..)]
  ring

theorem Point.paid_z (b : Fin m) : X^k ∣ coord a k x b (fixedZ a k x b (core l h)) := by
  have he : fixedZ a k x b (core l h)=
      fixedZ a k x b (forest l)-fixedZ a k x b (forest h) := by
    simp only [fixedZ,core,map_sub]
    ring
  rw [he,map_sub,p.z_product b x l p.left p.inL (fun _ => rfl),
    p.z_product b y h p.right p.inR p.same,← mul_sub]
  exact dvd_mul_right ..

end StanleyM3.FiveDetails
