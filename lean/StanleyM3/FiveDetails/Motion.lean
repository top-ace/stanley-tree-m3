module
public import StanleyM3.FiveDetails.Factors

/-! A direction commutes with the two free marks and fixes their slopes. The product rule can then be read at each genuine root. -/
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


open Cross (gapQ)
structure Motion (a k : ℕ) (l h : Multiset RTree) (M : Op) : Prop
    extends Action a (a-k) M where
  fixed : ∀ z ∈ l+h,M (slope (a-k) z)=0

def move (M : Op) (x : Fin m → RTree) (b : Fin m) := M (x b).Q
def change (M : Op) (x y : Fin m → RTree) (b : Fin m) := move M x b-move M y b
def joint (M : Op) (x y : Fin m → RTree) (b : Fin m) := move M x b+move M y b

variable {r₀ : RTree}
variable (p : Point g x y q w j)
variable (d₀ : Motion a k l h M)

theorem Motion.top_free (a k : ℕ) (l h : Multiset RTree)
    (h₀ : ∀ z ∈ l+h,z.order=a) :
    Motion a k l h (Pairing.part a) := by
  refine ⟨Action.atom ..,?_⟩
  intro z hz
  rw [Pairing.part_apply,slope,MvPolynomial.pderiv_comm,top_deriv (h₀ z hz),MvPolynomial.pderiv_one]

theorem Motion.mul (d₀ : Motion a k l h M) (ha : pderiv a A=0) (hz : pderiv (a-k) A=0) :
    Motion a k l h (A • M) := by
  refine ⟨d₀.toAction.mul ha hz,?_⟩
  intro z h
  rw [LinearMap.smul_apply,d₀.fixed z h,smul_zero]

theorem Motion.sub {M' : Op} (d₀ : Motion a k l h M) (d₁ : Motion a k l h M') :
    Motion a k l h (M-M') :=
  ⟨d₀.toAction.sub d₁.toAction,fun z hz => by
    rw [LinearMap.sub_apply,d₀.fixed z hz,d₁.fixed z hz,sub_zero]⟩

include p
theorem Point.new : Motion a k l h (Pairing.part (a-j)) := by
  refine ⟨Action.atom ..,?_⟩
  intro z hz
  rw [Pairing.part_apply,slope,MvPolynomial.pderiv_comm]
  exact (p.slope_null hz).2

omit p in
theorem Point.zder (_p : Point g x y q w j) : Motion a k l h (Pairing.part (a-k)) :=
  ⟨Action.atom ..,fun _ hz => slope_const (g.maximal _ hz) _p.high_z⟩

include d₀

theorem Motion.constant (hz : r₀ ∈ l+h) :
    pderiv a (M r₀.Q)=0 ∧ pderiv (a-k) (M r₀.Q)=0 := by
  constructor
  · obtain ⟨i,hi|hi⟩ := p.all hz
    · rw [← hi,← d₀.top,top_deriv (p.left_order i),d₀.one]
    rw [← hi,← d₀.top,top_deriv (p.right_order i),d₀.one]
  rw [← d₀.mark]
  exact d₀.fixed _ hz

theorem Motion.cost_eq (hz : r₀ ∈ l+h) :
    cost (freePrice a k) (M r₀.Q)=wt (M r₀.Q) :=
  Cross.price_inactive (d₀.constant p hz).1 (d₀.constant p hz).2 0

theorem Motion.diff_eq (b i : Fin m) :
    cost (freePrice a k) (move M x b-move M y i) = wt (move M x b-move M y i) := by
  rw [move,move,map_sub,d₀.cost_eq p (p.inL b),d₀.cost_eq p (p.inR i),map_sub]

theorem Motion.anchor (b : Fin m) (hb : M (x b).Q=0) :
    subst a (-tailQ (x b)) (M (core l h)) =
      -(∑ i,M (y i).Q * ∏ t ∈ univ.erase i,gapQ x y b t) := by
  have he : subst a (-tailQ (x b)) (M (forest l)) = 0 := by
    rw [d₀.of_forest p.left,map_sum]
    apply sum_eq_zero
    intro i _
    by_cases hi : i=b
    · rw [hi,hb,zero_mul,map_zero]
    rw [map_mul,map_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hi,mem_univ _⟩ :
      b ∈ univ.erase i) (by rw [Cross.attach_at (p.left_order b),sub_self]),mul_zero]
  rw [core,map_sub,map_sub,he,zero_sub,d₀.of_forest p.right,map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_prod,HighCol.fixed (d₀.constant p (p.inR i)).1]
  congr 1
  exact prod_congr rfl fun t _ => Cross.attach_at (p.right_order t) _

theorem Motion.root_rule (b : Fin m) :
    subst a (-tailQ (x b)) (M (core l h)) =
      M (x b).Q * subst a (-tailQ (x b)) (pderiv a (core l h)) +
        ∑ i,(move M x b-move M y i)*∏ t ∈ univ.erase i,gapQ x y b t := by
  have hc := d₀.constant p (p.inL b)
  have he := d₀.sub ((Motion.top_free a k l h g.maximal).mul hc.1 hc.2)
  have hh := he.anchor p b (by rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    Pairing.part_apply,top_deriv (p.left_order b),mul_one,sub_self])
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,Pairing.part_apply,
    top_deriv (p.right_order _),mul_one,map_sub,map_mul,HighCol.fixed hc.1] at hh
  rw [sub_eq_iff_eq_add] at hh
  rw [hh,add_comm,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [move,move]
  ring

end StanleyM3.FiveDetails
