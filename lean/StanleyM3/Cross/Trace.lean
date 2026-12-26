module
public import StanleyM3.Cross.LiftPower

/-! Moment bounds for paired slopes, their unmarked means, and a
single additional variation. No division by a slope difference enters. -/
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

open Pairing (CostLow Op)
variable {p' : ℕ} {D : Op} {f : ℕ → ℕ} {L U V : Fin m → R}

def Dual (n : ℕ) (L U : Fin m → R) :=
  ∀ j : ℕ, Agree n (∑ i,U i * L i^j) 0

def firstD (x y : Fin m → RTree) (D : Op) (i : Fin m) := D (x i).Q - D (y i).Q
def meanD (x y : Fin m → RTree) (D : Op) (i : Fin m) := D (x i).Q + D (y i).Q

structure Tilt (a k w n p' : ℕ) (l h : Multiset RTree) (D : Op) : Prop extends Action a (a-k) D where
  height : n ≤ w+p'
  cost : CostLow (price a k 0) n (D (core l h))
  low : ∀ z ∈ l+h, CostLow (price a k 0) p' (D z.Q)
  fixed : ∀ z ∈ l+h,D (slope (a-k) z)=0

theorem low_forest (hd : Action a r D) (he : ∀ z ∈ l,CostLow f p' (D z.Q)) :
    CostLow f p' (D (forest l)) := by
  induction l using Multiset.induction_on with
  | empty => rw [forest_zero,hd.one];exact low_zero _ _
  | cons z t ih =>
    rw [forest_cons]
    exact low_apply hd (he z (Multiset.mem_cons_self ..))
      (ih fun t ht => he _ (Multiset.mem_cons_of_mem ht))

theorem Action.kill_pow (h : Action a r D) (he : D A=0) (j : ℕ) : D (A^j)=0 := by
  induction j with
  | zero => rw [pow_zero,h.one]
  | succ j ih => rw [pow_succ,h.leibniz,ih,he,zero_mul,mul_zero,add_zero]

theorem Action.square (h : Action a r D) (F : R) : D (F^2)=2*F*D F := by
  rw [sq,h.leibniz];ring

variable (q : Opening a m s c k w H l h u v x y) (d₀ : Tilt a k w n p' l h D)
include q d₀

theorem Tilt.control (j t : ℕ) : Control (price a k 0) D w n p'
    (rawPower x (a-k) j t) (rawPower y (a-k) j t) := by
  have he : Control (price a k 0) D w n p' (forest l) (forest h) :=
    ⟨q.free_cost,by rw [← map_sub];exact d₀.cost,
      low_forest d₀.toAction (fun _ hz => d₀.low _ (Multiset.mem_add.mpr (.inl hz))),
      low_forest d₀.toAction (fun _ hz => d₀.low _ (Multiset.mem_add.mpr (.inr hz)))⟩
  exact Control.raw (Control.newton (he.elementary q.maximal q.paired q.pos d₀.toAction
    (price_top ..)) d₀.toAction d₀.height) d₀.toAction q.high_mark
    (price_last q.pos q.positive _) q.left_order q.right_order j t

theorem Tilt.variation : Dual n (top a k x) (firstD x y D) := by
  intro j
  have hv := ((d₀.control q 1 j).dir).original (price_le (Nat.zero_le _))
  rw [rawPower,rawPower,map_sum,map_sum,← sum_sub_distrib] at hv
  convert hv using 1
  apply sum_congr rfl
  intro i _
  rw [pow_one,pow_one,d₀.leibniz,d₀.leibniz,d₀.kill_pow (d₀.fixed _ (q.left_mem i)),
    d₀.kill_pow (d₀.fixed _ (q.right_mem i)),q.paired_slope,firstD,top]
  ring

theorem Tilt.mixed : Dual n (top a k x)
    (fun i => deltaQ x y i * meanD x y D i + firstD x y D i * sumQ x y i) := by
  intro j
  have hv := ((d₀.control q 2 j).dir).original (price_le (Nat.zero_le _))
  rw [rawPower,rawPower,map_sum,map_sum,← sum_sub_distrib] at hv
  convert hv using 1
  apply sum_congr rfl
  intro i _
  rw [d₀.leibniz,d₀.leibniz,d₀.kill_pow (d₀.fixed _ (q.left_mem i)),
    d₀.kill_pow (d₀.fixed _ (q.right_mem i)),q.paired_slope,d₀.square,d₀.square]
  simp only [firstD,meanD,deltaQ,sumQ,top]
  ring

omit q d₀ in
theorem no_tilt (a k w : ℕ) (l h : Multiset RTree) : Tilt a k w w 0 l h 0 :=
  ⟨Action.zero _ _,by omega,low_zero _ _,fun _ _ => low_zero _ _,fun _ _ => rfl⟩

omit d₀

theorem Opening.dual : Dual w (top a k x) (deltaQ x y) := by
  intro j
  have hv := (((no_tilt ..).control q 1 j).value).original (price_le (Nat.zero_le _))
  rw [rawPower,rawPower,← sum_sub_distrib] at hv
  convert hv using 1
  apply sum_congr rfl
  intro i _
  rw [pow_one,pow_one,q.paired_slope,deltaQ,top,sub_mul]

theorem Opening.mean : Dual w (top a k x) (fun i => deltaQ x y i * sumQ x y i) := by
  intro j
  have hv := (((no_tilt ..).control q 2 j).value).original (price_le (Nat.zero_le _))
  rw [rawPower,rawPower,← sum_sub_distrib] at hv
  convert hv using 1
  apply sum_congr rfl
  intro i _
  rw [q.paired_slope]
  simp only [deltaQ,sumQ,top]
  ring

end StanleyM3.Cross
