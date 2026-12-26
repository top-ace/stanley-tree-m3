module
public import StanleyM3.FiveDetails.Room

/-! An exactly paired next column with enough cost range is affine at every layer. -/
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
include p

theorem Point.both_bound (i : Fin m) : (wt (both a j x y i)).natDegree≤j := by
  rw [both,map_add]
  exact natDegree_add_le_of_degree_le ((slope_bound (p.left_order i) _).trans (by omega))
    ((slope_bound (p.right_order i) _).trans (by omega))

theorem Point.adj_bound (b z i : Fin m) :
    (wt (move (adj a k j x y b z) x i)).natDegree≤j+k := by
  have hd : (wt (den k x b z)).natDegree≤k := by
    rw [p.den_pure b z];exact natDegree_C_mul_X_pow_le ..
  have hg (i) : (wt (gap k x b i)).natDegree≤k := by
    rw [gap,p.node_pure i b];exact natDegree_C_mul_X_pow_le ..
  have hl : (wt (slopeAt a j x i)).natDegree≤j :=
    (slope_bound (p.left_order i) _).trans (by omega)
  rw [p.adj_left,cleared,map_sub,map_sub,map_mul,map_mul,map_mul,map_sub]
  refine (natDegree_sub_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_)
  · rw [Nat.add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add hd hl)
  · rw [Nat.add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add (hg z) (p.both_bound b))
  exact natDegree_mul_le.trans (Nat.add_le_add ((natDegree_sub_le ..).trans
    (max_le (p.both_bound z) (p.both_bound b))) (hg i))

theorem Point.paired_condition (b z : Fin m) (hn : n≤a)
    (he : ∀ i,jump a j x y i=0) :
    Conditions a m k n l h (adj a k j x y b z) := by
  refine ⟨p.adjust b z,hn,p.adj_lower b z,?_⟩
  intro r t ht
  rw [(p.adjust b z).highest p ht,p.adj_change]
  simp only [he,mul_zero,pencil,map_zero,zero_mul,sum_const_zero,coeff_zero,smul_zero]
  exact Cross.low_zero _ _

theorem Point.paired_action (hbz : b≠z) (hn : w+j+1≤a+k)
    (he : ∀ i,jump a j x y i=0) (i : Fin m) :
    move (adj a k j x y b z) x i=0 := by
  let n := w+j+1-k
  have hw := p.order
  have hk := p.above
  have ht : n≤a := by unfold n;omega
  have hv (i) : change (adj a k j x y b z) x y i=0 := by simp only [p.adj_change,he,mul_zero]
  have hh (i) : Agree n (change (adj a k j x y b z) x y i) 0 := by
    rw [hv];exact Agree.refl _ _
  have hc := (p.paired_condition b z ht he).precision p (p.adj_zero b z).1
    (p.adj_zero b z).2 hbz hh (by omega) (by omega) le_rfl
  have hs := p.two_zero hc (p.adj_zero b z).1 (p.adj_zero b z).2 hbz
    (by unfold n;omega : j+k+1+w≤n+2*k)
  have h₁ : Small (j+k+1) (adj a k j x y b z) x y := Small.of_both
    (fun i => by rw [hv];exact Agree.refl _ _) hs
  exact (h₁ i).1.eq_of_bound (Nat.lt_succ_of_le (p.adj_bound b z i)) (by simp)

theorem Point.paired_line (hbz : b≠z) (hn : w+j+1≤a+k)
    (he : ∀ i,jump a j x y i=0) (i : Fin m) :
    liftF (slopeAt a j x i)=line a k j x y b z i := by
  have ht := p.scaled_left hbz i
  rw [p.paired_action hbz hn he i,show liftF 0=0 by simp [liftF]] at ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (p.scale_ne hbz))

theorem Point.paired_affine (hn : w+j+1≤a+k) (he : ∀ i,jump a j x y i=0) :
    ∃ f₀ f₁ : Fr[X],∀ t ∈ l+h,liftF (Path.E t j)=f₀+f₁*C (emb (label k t)) := by
  have hm := p.many
  let b : Fin m := ⟨0,by omega⟩
  let z : Fin m := ⟨1,by omega⟩
  have hbz : b≠z := by simp [b,z]
  refine ⟨intercept a k j x y b z,incline a k j x y b z,fun t ht => ?_⟩
  rw [Path.E_eq (g.maximal t ht)]
  obtain ⟨i,h|h⟩ := p.all ht
  · rw [← h];exact p.paired_line hbz hn he i
  rw [← h,p.same,show pderiv (a-j) (y i).Q=slopeAt a j x i from
    (sub_eq_zero.mp (he i)).symm]
  exact p.paired_line hbz hn he i

end StanleyM3.FiveDetails
