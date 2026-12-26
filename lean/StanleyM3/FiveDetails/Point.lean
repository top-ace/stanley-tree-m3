module
public import StanleyM3.Gamma.Endpoint
public import StanleyM3.Cross.PriceShift

/-! A differentiated position after the shared label, with no half-order restriction on this new mark. -/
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


def slopeAt (a j : ℕ) (x : Fin m → RTree) (i : Fin m) := slope (a-j) (x i)
def nodes (k : ℕ) (x : Fin m → RTree) (i : Fin m) := label k (x i)
def jump (a j : ℕ) (x y : Fin m → RTree) (i : Fin m) := slopeAt a j x i-slopeAt a j y i
def both (a j : ℕ) (x y : Fin m → RTree) (i : Fin m) := slopeAt a j x i+slopeAt a j y i

structure Point (g : Data a m s k l h u) (x y : Fin m → RTree) (q w j : ℕ) : Prop
    extends Frame g x y q w where
  after : k<j
  through : j≤q

structure Variation (g : Data a m s k l h u) (x y : Fin m → RTree) (q w j μ : ℕ) : Prop
    extends Point g x y q w j where
  least : ∀ i,Agree μ (jump a j x y i) 0
  witness : ∃ i,Starts μ (jump a j x y i)

variable (p : Point g x y q w j)
include p

theorem Point.left_order (i : Fin m) : (x i).order=a := g.left _ (p.memL i)
theorem Point.right_order (i : Fin m) : (y i).order=a := g.right _ (p.memR i)
omit p in
theorem Point.many (_p : Point g x y q w j) : 4 ≤ m := g.onepair.1
theorem Point.top : w+k<a := by have := p.clearance g.onepair.2.1;omega
theorem Point.budget : j≤w := p.through.trans p.before.le
theorem Point.high_mark : k<a-j := by have := p.top;have := p.budget;omega
omit p in
theorem Point.high_z (_p : Point g x y q w j) : a<2*(a-k) := by have := g.short;omega
omit p in
theorem Point.price_z (_p : Point g x y q w j) : freePrice a k (a-k)=0 := Cross.price_last g.pos g.positive _
omit p in
theorem Point.price_le (_p : Point g x y q w j) (n : ℕ) : freePrice a k n ≤ n := Cross.price_le (Nat.zero_le _) _

theorem Point.slope_pair (i : Fin m) : slopeAt a k y i=slopeAt a k x i :=
  p.matched_mark g.upper g.short le_rfl p.above i

theorem Point.node_diff (i t : Fin m) :
    slopeAt a k x i-slopeAt a k x t=nodes k x i-nodes k x t :=
  Pairing.slope_difference g.toPair g.failure g.common (p.inL t) (p.inL i)

theorem Point.node_ne (he : i₀ ≠ t₀) : nodes k x i₀-nodes k x t₀ ≠ 0 :=
  sub_ne_zero.mpr (p.unique.ne he)

omit p in
theorem Point.node_pure (_p : Point g x y q w j) (i t : Fin m) :
    Pure k (nodes k x i-nodes k x t) := by
  rw [nodes,nodes,label,label,← Path.layer_sub]
  exact layer_pure ..

theorem Point.slope_start (he : i₀ ≠ t₀) :
    Starts k (slopeAt a k x i₀-slopeAt a k x t₀) := by
  rw [p.node_diff]
  have hh := p.node_pure i₀ t₀
  exact ⟨(Pairing.weight_pure hh).low,(Cross.layer_self hh).trans_ne (p.node_ne he)⟩

theorem Point.slope_null {z : RTree} (hz : z ∈ l+h) :
    pderiv a (slope (a-j) z)=0 ∧ pderiv (a-k) (slope (a-j) z)=0 :=
  Cross.fixed_slope (g.maximal _ hz) p.high_mark

theorem Point.slope_at_zero (i t : Fin m) :
    layer (slopeAt a j x i) 0=layer (slopeAt a j y t) 0 := by
  have ht := p.high_mark
  have ha := g.positive
  have hp := p.after
  rw [slopeAt,slopeAt,M3.slope_zero (p.left_order i) (by omega) (by omega),
    M3.slope_zero (p.right_order t) (by omega) (by omega)]
  exact congrArg (Nat.cast : ℕ → R) (p.table (a-j) (by omega) (by omega) _ (p.inL i) _ (p.inR t))

theorem Point.jump_low (i : Fin m) : Agree 1 (jump a j x y i) 0 := by
  apply agree_zero.mpr
  intro t ht
  rw [show t=0 by omega,jump,Path.layer_sub,p.slope_at_zero,sub_self]

theorem Point.jump_high (i : Fin m) : (wt (jump a j x y i)).natDegree ≤ j := by
  rw [jump,map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((slope_bound (p.left_order i) _).trans (by omega))
    ((slope_bound (p.right_order i) _).trans (by omega)))


theorem Point.jump_at {i : Fin m} (he : Agree j (jump a j x y i) 0) :
    jump a j x y i=layer ((x i).P-(y i).P) j := by
  have h₀ := p.high_mark
  have hp := p.after
  have hv : ∀ z ∈ l+h, Agree j (slope (a-j) z) (pderiv (a-j) z.P) := by
    intro z hz d hd
    have hh := Connected.pderiv_Q_below z hd (by rw [g.maximal z hz];omega)
    rwa [g.maximal z hz] at hh
  have hd : ∀ z ∈ l+h,(wt (pderiv (a-j) z.P)).natDegree < j := by
    intro z hz
    exact (pd_bound (Nat.le_sub_one_of_lt (z.P_degree.trans_eq (g.maximal _ hz))) _).trans_lt
      (by omega)
  have hh := ((hv _ (p.inL i)).symm.trans ((agree_sub.mp he).trans
    (hv _ (p.inR i)))).eq_of_bound (hd _ (p.inL i)) (hd _ (p.inR i))
  have hs (z) (hz : z ∈ l+h) := Connected.pderiv_Q z (j:=j) (by rw [g.maximal z hz];omega)
  have hx := hs _ (p.inL i)
  have hy := hs _ (p.inR i)
  rw [p.left_order] at hx
  rw [p.right_order] at hy
  rw [jump,slopeAt,slopeAt,slope,slope,hx,hy,hh,Path.layer_sub]
  ring

theorem Point.jump_at_q (hj : j=q) (i : Fin m) : jump a j x y i≠0 := by
  intro he
  have h₀ := p.jump_at (i:=i) (by rw [he];exact Agree.refl _ _)
  have h₁ := (p.diagP i).2
  rw [he,hj] at h₀
  rw [← neg_sub,layer,map_neg,coeff_neg] at h₁
  exact h₁ (neg_eq_zero.mpr h₀.symm)

theorem Point.variation (hh : ∃ i,jump a j x y i≠0) : ∃ μ,Variation g x y q w j μ := by
  obtain ⟨i,hi⟩ := hh
  let S := univ.filter (fun t => jump a j x y t≠0)
  obtain ⟨t,ht,hmin⟩ := exists_min_image S (fun t => first (jump a j x y t))
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨_,p,?_,t,starts (mem_filter.mp ht).2⟩
  intro u
  by_cases he : jump a j x y u=0
  · rw [he];exact Agree.refl _ _
  exact (starts he).1.mono (hmin u (mem_filter.mpr ⟨mem_univ _,he⟩))

omit p
variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.pos : 0<μ := by
  obtain ⟨i,hi⟩ := v₀.witness
  exact Nat.pos_of_ne_zero fun hz => hi.2 (layers_agree (v₀.jump_low i) (by omega))

theorem Variation.upper : μ≤j := by
  obtain ⟨i,hi⟩ := v₀.witness
  exact le_of_not_gt fun hn => hi.2
    (coeff_eq_zero_of_natDegree_lt ((v₀.jump_high i).trans_lt hn))

end StanleyM3.FiveDetails
