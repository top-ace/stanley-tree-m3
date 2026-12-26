module
public import StanleyM3.Cross.Early

/-! Extend the paired routes into the next known interval. -/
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
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

theorem extend_route (hh : 2*(k+j) ≤ z.order) (hp : Present z k)
    (hv : Present (lower z k) j) :
    route z (k+j) = route z k ++ route (lower z k) j := by
  have he := (present_shift hp (by omega)).mp hv
  obtain ⟨q,hr,hl,hs⟩ := nested_positions hp he (by omega) (by omega)
  have h₀ := hp.add_order
  rw [hr,(identify (by omega : 2*j ≤ (lower z k).order) (show span q=j by omega) hl.symm).1]

theorem extend_known (hh : 2*(k+j) ≤ z.order)
    (hp : Present z k) (hp' : Present z' k) (hs : SameThrough z z' k)
    (hl : SameThrough (lower z k) (lower z' k) j) : SameThrough z z' (k+j) := by
  apply (sameThrough_iff hs.order).mpr
  intro i hi hi'
  by_cases hk : i ≤ k
  · exact (sameThrough_iff hs.order).mp hs i hk hi'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
  have hb := hs.order
  have hp₁ : Present z (k+d) ↔ Present z' (k+d) := by
    rw [← present_shift hp (by omega),← present_shift hp' (by omega)]
    exact hl.present d (by omega)
  refine code_eq_iff.mpr ⟨hp₁,?_⟩
  intro hp₂
  have ht := (present_shift hp (by omega : k+(k+d) ≤ z.order)).mpr hp₂
  have h₀ := hp.add_order
  rw [upper,upper,extend_route (by omega) hp ht,
    extend_route (by omega) hp' ((hl.present d (by omega)).mp ht),
    hs.route_eq le_rfl (by omega),hl.route_eq (by omega) (by omega)]

theorem slope_agree (hp : SameThrough z z' j) (hh : 2*j < z.order) (ht : Agree n z.P z'.P) :
    Agree n (E z j) (E z' j) := by
  rw [convolution z hh,convolution z' (hh.trans_eq hp.order)]
  apply agree_sum
  intro i _
  rw [hp.K_eq (show j-i ≤ j by omega) (by omega)]
  apply (Agree.refl _ _).mul
  by_cases hi : i < n
  · rw [ht i hi];exact Agree.refl _ _
  exact fun j hj => (upper_low z (show j < i by omega)).trans (upper_low z' (by omega)).symm

theorem Opening.pair_route (g : Opening a m s c k w H l h u v x y) (i : Fin m) :
    SameThrough (x i) (y i) k := by
  apply (sameThrough_iff ((g.left_order i).trans (g.right_order i).symm)).mpr
  intro j hj hp
  rcases hj.eq_or_lt with e|e
  · subst j
    exact code_eq_iff.mpr ⟨iff_of_true (g.present (g.left_mem i)) (g.present (g.right_mem i)),
      fun _ => (g.paired.same i).symm⟩
  exact g.failure.before.upper _ (by omega) hp _ (g.left_mem i) _ (g.right_mem i)

variable (g : Alternate a m s c k w H l h u v x y) (f : Frames a k d x y W P)
include g

theorem Alternate.follow_half : 2*(k+H) < a := by
  have := g.short;have := g.triple;omega

theorem Alternate.follow_pair (i : Fin m) :
    Agree k (slope (a-k-H) (x i)) (slope (a-k-H) (y i)) := by
  have hh := g.follow_half.trans_eq (g.left_order i).symm
  have hv := extend_known hh.le (g.present (g.left_mem i)) (g.present (g.right_mem i))
    (g.pair_route i) (g.early _ (g.left_mem i) _ (g.right_mem i))
  have hs := slope_agree hv hh (g.failure.prefix.cross (g.paired.mem_left i) (g.paired.mem_right i))
  rw [E_eq (g.left_order i),E_eq (g.right_order i),← Nat.sub_sub] at hs
  exact hs

include f

theorem Frames.follow_column : Column a k (a-k-H) H l h := by
  have hh := g.follow_half
  have hk := g.positive
  refine ⟨by omega,by omega,g.hlt.le,?_⟩
  intro z hz z' hz'
  have aux (u) (hu : u ∈ l+h) := (f.transfer g.toOpening (j:=H) hu
    (g.deep le_rfl).1).mono (show H ≤ d+H by omega)
  exact (aux _ hz).trans (((f.trunks g.toOpening hz hz').mul
    (slope_agree (g.early _ hz _ hz') (by rw [g.low_order hz];exact (g.deep le_rfl).2)
      (f.lower_common g.toOpening hz hz'))).trans (aux _ hz').symm)

end StanleyM3.Cross
