module
public import StanleyM3.FiveDetails.Motion

/-! A diagonal estimate for the derivative of the full product. -/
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
variable (p : Point g x y q w j)
variable (d₀ : Motion a k l h M)

open Cross (gapQ)
def rootValue (a : ℕ) (x : Fin m → RTree) (i : Fin m) (F : R) :=
  subst a (-tailQ (x i)) F

def summand (M : Op) (x y : Fin m → RTree) (b i : Fin m) :=
  (move M x b-move M y i)*∏ t ∈ univ.erase i,gapQ x y b t

def remainder (a : ℕ) (l h : Multiset RTree) (M : Op)
    (x y : Fin m → RTree) (b : Fin m) :=
  M (x b).Q * rootValue a x b (pderiv a (core l h)) +
      ∑ i ∈ univ.erase b,summand M x y b i

include p
theorem Point.Wt : q+(m-2)*k+k=w := by
  rw [add_assoc,← Nat.succ_mul,show (m-2).succ=m-1 by have := p.many;omega,p.order]

include d₀
theorem Motion.split (b : Fin m) :
    rootValue a x b (M (core l h))=summand M x y b b+remainder a l h M x y b := by
  rw [rootValue,d₀.root_rule p b,← add_sum_erase _ _ (mem_univ b),add_left_comm]
  rfl

theorem Motion.difference (b i : Fin m) (hh : Agree n (move M x b-move M y i) 0) :
    CostLow (freePrice a k) n (move M x b-move M y i) := by
  rw [CostLow,d₀.diff_eq p]
  simpa only [sub_zero] using agree_iff.mp hh

theorem Motion.remainder (b : Fin m)
    (hl : Agree r (move M x b) 0) (hn : n≤w+r)
    (ho : ∀ i,i≠b → Agree d (move M x b-move M y i) 0)
    (ht : n+k≤w+d) :
    CostLow (freePrice a k) n (FiveDetails.remainder a l h M x y b) := by
  have hm : CostLow (freePrice a k) r (M (x b).Q) := by
    rw [CostLow,d₀.cost_eq p (p.inL b)]
    simpa only [sub_zero,move] using agree_iff.mp hl
  have hx : CostLow (freePrice a k) w (rootValue a x b (pderiv a (core l h))) :=
    Cross.subst_low_cost (Cross.price_a ..) (Cross.zero_partial (Cross.price_a ..) p.core_cost) _
  apply ((hm.mul hx).mono (by omega)).add
  apply Cross.cost_sum
  intro i hi
  have hh := (mem_erase.mp hi).1
  exact ((d₀.difference p b i (ho i hh)).mul (p.other_product hh)).mono (by
    have := p.Wt;omega)

theorem Motion.root_low (b : Fin m)
    (hl : Agree r (move M x b) 0) (hn : n≤w+r)
    (ho : ∀ i,i≠b → Agree d (move M x b-move M y i) 0) (ht : n+k≤w+d)
    (hd : Agree μ (change M x y b) 0) (he : n≤μ+(m-1)*k) :
    CostLow (freePrice a k) n (rootValue a x b (M (core l h))) := by
  rw [d₀.split p]
  apply CostLow.add _ (d₀.remainder p b hl hn ho ht)
  exact ((d₀.difference p _ _ hd).mul (p.off_product b).dvd).mono he

theorem Motion.root_at (b : Fin m)
    (hl : Agree r (move M x b) 0) (hn : n<w+r)
    (ho : ∀ i,i≠b → Agree d (move M x b-move M y i) 0) (ht : n+k<w+d)
    (hd : Agree μ (change M x y b) 0) (he : n=μ+(m-1)*k) :
    At (cost (freePrice a k) (rootValue a x b (M (core l h)))) n
      ((1+StanleyM3.p (a-k))^(m-1) * (layer (change M x y b) μ * Gamma.discr x k b)) := by
  have hv : At (cost (freePrice a k) (change M x y b)) μ (layer (change M x y b) μ) :=
    ⟨d₀.difference p _ _ hd, by rw [change,d₀.diff_eq p];rfl⟩
  have hh := hv.mul (p.off_product b)
  rw [← map_mul,← he,mul_left_comm (layer _ _)] at hh
  have hz := Cross.zero_at (d₀.remainder p b hl hn ho (by omega : n+1+k≤w+d))
  rw [d₀.split p,map_add]
  simpa only [add_zero,summand,change] using hh.add hz

end StanleyM3.FiveDetails
