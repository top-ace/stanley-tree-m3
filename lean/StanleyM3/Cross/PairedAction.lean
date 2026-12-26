module
public import StanleyM3.Cross.Triangle

/-! A paired direction loses the highest possible total mark degree. -/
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

open Pairing (Op)
variable {D : Op} {t : ℕ} {z : RTree}

theorem pd_sum {ι : Type} (a j : ℕ) (S : Finset ι) (f : ι → R) :
    pd a j (∑ i ∈ S,f i) = ∑ i ∈ S,pd a j (f i) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [pd_succ,ih,map_sum]

theorem mix_sum {ι : Type} (a r j t : ℕ) (S : Finset ι) (f : ι → R) :
    mix a r j t (∑ i ∈ S,f i) = ∑ i ∈ S,mix a r j t (f i) := by
  simp only [mix,pd_sum]

theorem mix_list (ho : ∀ i,(x i).order=a) (hr : a < 2*r) (S : Finset (Fin m))
    (hj : j+t=S.card) :
    mix a r j t (∏ i ∈ S,(x i).Q) =
      (j.factorial*t.factorial) • (∏ i ∈ S, ((1:R[X])+X*C (slope r (x i)))).coeff t := by
  have ha : ∀ z ∈ S.val.map x,z.order=a := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact ho _
  rw [← forest_list,mix_top ha hr (by simpa using hj),sel,Multiset.map_map]
  rfl

structure Joint (a k : ℕ) (x y : Fin m → RTree) (D : Op) : Prop extends Action a (a-k) D where
  paired : ∀ i,D (x i).Q = D (y i).Q
  top_fixed : ∀ i,pderiv a (D (x i).Q) = 0
  mark_fixed : ∀ i,pderiv (a-k) (D (x i).Q) = 0

variable (q : Opening a m s c k w H l h u v x y) (hd : Joint a k x y D)
include q hd

theorem Joint.bound : MarkBound a (a-k) (m-1) (D (core l h)) := by
  intro j t h₀
  rw [core,map_sub,hd.of_forest q.paired.left,hd.of_forest q.paired.right,
    mix_sub,mix_sum,mix_sum,sub_eq_zero]
  apply sum_congr rfl
  intro i _
  have hh : j+t=(univ.erase i).card := by simpa using h₀
  have aux (F) : mix a (a-k) j t (D (x i).Q * F) = D (x i).Q * mix a (a-k) j t F := by
    rw [mix,pd_const_mul (hd.top_fixed i),pd_const_mul (hd.mark_fixed i)];rfl
  rw [← hd.paired i,aux,aux,mix_list q.left_order q.high_mark _ hh,
    mix_list q.right_order q.high_mark _ hh]
  simp only [q.paired_slope,top]

theorem Joint.tilt (hs : Pairing.CostLow (freePrice a k) (w+n) (D (core l h)))
    (hv : ∀ i,Agree n (D (x i).Q) 0) : Tilt a k w (w+n) n l h D := by
  have he (z) (hz : z ∈ l+h) : ∃ i,D z.Q = D (x i).Q := by
    rcases Multiset.mem_add.mp hz with hz|hz
    · obtain ⟨i,rfl⟩ := q.paired.cover_left hz
      exact ⟨i,rfl⟩
    obtain ⟨i,rfl⟩ := q.paired.cover_right hz
    exact ⟨i,(hd.paired i).symm⟩
  refine ⟨hd.toAction,le_rfl,hs,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := he _ hz
    rw [hi]
    exact cost_inactive (hd.top_fixed i) (hd.mark_fixed i) (hv i)
  intro z hz
  obtain ⟨i,hi⟩ := he _ hz
  rw [slope,hd.mark,hi,hd.mark_fixed]

theorem Joint.dual (hs : Pairing.CostLow (freePrice a k) (w+n) (D (core l h)))
    (hv : ∀ i,Agree n (D (x i).Q) 0) :
    Dual (w+n) (top a k x) (fun i => deltaQ x y i * D (x i).Q) := by
  intro j
  have hh := ((hd.tilt q hs hv).mean_regular q) j
  apply Agree.cancel_smul (by decide : 2 ≠ 0)
  rw [smul_zero,smul_sum]
  convert hh using 1
  apply sum_congr rfl
  intro i _
  simp only [meanD,← hd.paired,two_smul]
  ring

end StanleyM3.Cross
